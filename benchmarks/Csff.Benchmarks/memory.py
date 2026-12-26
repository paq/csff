"""Measure fresh native processes using the kernel's peak resident set."""

import argparse
import os
import re
import statistics
import subprocess
import sys
import tempfile
import time


if os.name == "nt":
    import ctypes
    from ctypes import wintypes

    class ProcessMemoryCounters(ctypes.Structure):
        _fields_ = [
            ("cb", wintypes.DWORD),
            ("PageFaultCount", wintypes.DWORD),
            ("PeakWorkingSetSize", ctypes.c_size_t),
            ("WorkingSetSize", ctypes.c_size_t),
            ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
            ("QuotaPagedPoolUsage", ctypes.c_size_t),
            ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
            ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
            ("PagefileUsage", ctypes.c_size_t),
            ("PeakPagefileUsage", ctypes.c_size_t),
        ]

    memory_info = ctypes.WinDLL("kernel32", use_last_error=True).K32GetProcessMemoryInfo
    memory_info.argtypes = [wintypes.HANDLE, ctypes.POINTER(ProcessMemoryCounters), wintypes.DWORD]
    memory_info.restype = wintypes.BOOL


def wait_peak_mib(child):
    if os.name == "nt":
        child.wait()
        # The process handle stays valid after exit, including for very short runs.
        counters = ProcessMemoryCounters()
        counters.cb = ctypes.sizeof(counters)
        if not memory_info(int(child._handle), ctypes.byref(counters), counters.cb):
            raise ctypes.WinError(ctypes.get_last_error())
        return counters.PeakWorkingSetSize / 1048576

    _, status, usage = os.wait4(child.pid, 0)
    child.returncode = os.waitstatus_to_exitcode(status)
    return usage.ru_maxrss / (1048576 if sys.platform == "darwin" else 1024)


def measure(binary, path, expected):
    with tempfile.TemporaryFile() as log:
        start = time.perf_counter()
        with subprocess.Popen([binary, "--check", "--no-cache", path], stderr=log) as child:
            mib = wait_peak_mib(child)
            wall_ms = (time.perf_counter() - start) * 1000
        log.seek(0)
        summary = re.search(
            rb"Checked (\d+) C# files in (\d+)ms "
            rb"\(0 cached, (\d+) changed, (\d+) unverified\)",
            log.read(),
        )
        if child.returncode != 1 or not summary:
            raise RuntimeError(f"Unexpected check result for {path}")
        files, ms, changed, unverified = map(int, summary.groups())
        if (files, changed, unverified) != expected:
            raise RuntimeError(f"Inconsistent results for {binary} on {path}: {summary[0]!r}")
        return mib, ms, wall_ms


def report(values):
    mean = statistics.mean(values)
    cv = statistics.stdev(values) / mean if mean else 0
    return f"{statistics.median(values):.2f} (CV {cv:.2%}) {[round(x, 2) for x in values]}"


def compare(name, expected, binaries, runs):
    source = os.environ["CSFF_" + name]
    samples = [[] for _ in binaries]
    for binary in binaries:
        measure(binary, source, expected)  # warm the filesystem cache
    order = range(len(binaries))
    for i in range(runs):
        for j in (reversed(order) if i % 2 else order):
            samples[j].append(measure(binaries[j], source, expected))

    for binary, values in zip(binaries, samples):
        rss, times, wall = zip(*values)
        print(name, expected, binary, "MiB", report(rss), "ms", report(times),
              "wall ms", report(wall))
    if len(binaries) == 2:
        for label, column in [("peak MiB", 0), ("wall ms", 2)]:
            ratios = [new[column] / old[column] for old, new in zip(*samples)]
            print(name, label, "median paired change", f"{statistics.median(ratios) - 1:+.2%}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("--baseline", help="alternate runs with this native binary")
    parser.add_argument("--runs", type=int, default=7)
    args = parser.parse_args()
    if args.runs < 2:
        parser.error("--runs must be at least 2")

    workloads = {
        "MEDIUM": (1, 1, 0),
        "LARGE": (1, 1, 0),
        "ASPNETCORE": (10769, 8398, 3),
        "POWERSHELL": (1251, 1168, 0),
    }
    binaries = [args.baseline, args.binary] if args.baseline else [args.binary]
    for name, expected in workloads.items():
        compare(name, expected, binaries, args.runs)
