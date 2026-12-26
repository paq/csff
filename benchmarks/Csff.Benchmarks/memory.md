# CLI memory

From the csff root, fetch clean, LF checkouts outside the working tree. Keep their absolute paths identical across runs because discovery allocates paths.

```sh
export CSFF_ASPNETCORE=/tmp/aspnetcore CSFF_POWERSHELL=/tmp/PowerShell
fetch_corpus() {
    git init "$1" &&
    git -C "$1" fetch --depth 1 "https://github.com/$2.git" "$3" &&
    git -C "$1" -c core.autocrlf=false checkout --detach FETCH_HEAD
}
fetch_corpus "$CSFF_ASPNETCORE" dotnet/aspnetcore d7870e7ec8da214eb96f96f5512aad0d89bfef11
fetch_corpus "$CSFF_POWERSHELL" PowerShell/PowerShell 60ff39ac44a0cc6a12879e0b14ad8cb3d9967e85
export CSFF_MEDIUM="$CSFF_ASPNETCORE/src/Components/Analyzers/src/VirtualizeSpacerElementAnalyzer.cs"
export CSFF_LARGE="$CSFF_ASPNETCORE/src/Components/Components/test/RendererTest.cs"

dotnet build -t:Native
python3 benchmarks/Csff.Benchmarks/memory.py out/csff/bin/Csff.Cli
dotnet build -c Release benchmarks/Csff.Benchmarks
for i in 1 2 3 4 5; do
    dotnet run --no-build -c Release --project benchmarks/Csff.Benchmarks -- --filter '*Corpus*' --warmupCount 2 --iterationCount 3 --launchCount 1 --invocationCount 1 --unrollFactor 1 --inProcess
done
```

Both run `--check --no-cache` at default parallelism. The Python 3 driver starts a fresh Native AOT process for each sample. It reads peak RSS from `wait4` on macOS and Linux or the peak working set from `GetProcessMemoryInfo` on Windows. It checks file, change and unverified counts for the warmup and all seven measured runs. Exit 1 is expected. To check output separately, set `CSFF_OUTPUT_DIGEST` to a different file per run and compare the sorted path, status and SHA-256 records with `cmp`. Unset it and `CSFF_RUN_STATS` when measuring.

For a paired comparison, save the baseline binary before rebuilding and use the same input paths for both versions. On Windows use the `.exe` paths.

```sh
python3 benchmarks/Csff.Benchmarks/memory.py out/csff/bin/Csff.Cli --baseline /tmp/csff-before --runs 24
```

The driver warms up both binaries once per input and alternates which runs first in each pair. It reports the CLI's own elapsed time and wall time from process launch through exit. The paired changes use the median of the candidate-to-baseline ratios for wall time and peak memory. A negative change means a shorter run or less memory.

BenchmarkDotNet 0.15.8 needs `--inProcess` on .NET 11. MemoryDiagnoser measures a complete managed Program.run including discovery and reporting to a null writer, with warm shared pools and normal GC. Use the same four cases together in the default order. Each launch gives one diagnostic sample per case (the raw `// GC:` line gives Gen0/1/2, bytes and operation count). Short iterations are for memory, not timing.

## Baseline at 5aa9366

Apple M6, 12 cores, macOS 27.0.1 arm64, SDK 11.0.100. Medians with sample standard deviation divided by mean (CV). File counts include skipped paths. ASP.NET Core had three unverified files.

| Input | Files | Native peak MiB (CV) | Managed bytes/run (CV) | Bytes/file | Gen0/1/2 per run |
| --- | ---: | ---: | ---: | ---: | ---: |
| Medium (20,233 B) | 1 | 18.59 (0.10%) | 348,520 (0.04%) | 348,520 | 0/0/0 |
| Large (250,526 B) | 1 | 29.23 (0.11%) | 1,071,192 (0.01%) | 1,071,192 | 0/0/0 |
| ASP.NET Core | 10,769 | 393.80 (2.85%) | 202,192,696 (0.37%) | 18,775 | 14/3/0 |
| PowerShell | 1,251 | 363.02 (0.79%) | 130,801,688 (2.19%) | 104,558 | 3/1/0 |
