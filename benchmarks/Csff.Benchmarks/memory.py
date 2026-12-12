"""Measure fresh native processes using the kernel's child high-water mark."""

import os
import re
import statistics
import subprocess
import sys
import tempfile


def measure(binary, path):
    with tempfile.TemporaryFile() as log:
        with subprocess.Popen([binary, "--check", "--no-cache", path], stderr=log) as child:
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        log.seek(0)
        summary = re.search(
            rb"Checked (\d+) C# files in (\d+)ms "
            rb"\(0 cached, (\d+) changed, (\d+) unverified\)",
            log.read(),
        )
        if child.returncode != 1 or not summary:
            raise RuntimeError(f"Unexpected check result for {path}")
        files, ms, changed, unverified = map(int, summary.groups())
        mib = usage.ru_maxrss / (1048576 if sys.platform == "darwin" else 1024)
        return (files, changed, unverified), mib, ms


def report(values):
    mean = statistics.mean(values)
    cv = statistics.stdev(values) / mean if mean else 0
    return f"{statistics.median(values):.2f} (CV {cv:.2%}) {[round(x, 2) for x in values]}"


if __name__ == "__main__":
    workloads = {
        "MEDIUM": (1, 1, 0),
        "LARGE": (1, 1, 0),
        "ASPNETCORE": (10769, 8398, 3),
        "POWERSHELL": (1251, 1168, 0),
    }
    for name, expected in workloads.items():
        source = os.environ["CSFF_" + name]
        measure(sys.argv[1], source)  # warm the filesystem cache
        counts, rss, times = zip(*(measure(sys.argv[1], source) for _ in range(7)))
        if any(count != expected for count in counts):
            raise RuntimeError(f"Inconsistent results for {name}")
        print(name, expected, "MiB", report(rss), "ms", report(times))
