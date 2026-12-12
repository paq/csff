# Csff.ToolComparison

Benchmarks `csff` against CSharpier and `dotnet format whitespace` across `dotnet/*` repositories at pinned commits. It writes [`results/results.json`](results/results.json) and two SVG charts, each in a light and a dark version: wall-clock time ([`time-light.svg`](results/time-light.svg)) and peak memory ([`memory-light.svg`](results/memory-light.svg)). Then it updates the charts and results tables in [`README.md`](../../README.md).

## Usage

Run the full benchmark. It builds `csff` from this checkout with Native AOT, fetches the pinned commits, measures, renders the charts, and updates `README.md`:

```sh
dotnet run -c Release --project benchmarks/Csff.ToolComparison
```

Measure only `csff` again after a change to it, such as a memory reduction. The numbers for CSharpier and `dotnet format` are kept from `results.json`:

```sh
dotnet run -c Release --project benchmarks/Csff.ToolComparison -- --tools csff
```

Redraw the charts and update `README.md` from the existing `results.json` without measuring:

```sh
dotnet run -c Release --project benchmarks/Csff.ToolComparison -- --render-only
```

## Method

- **Corpus.** Each repository is a shallow clone of one commit, pinned in `pinnedRepositories` in [`Measure.fs`](Measure.fs). Before every run, `git reset --hard` and `git clean -fdx` return it to a fresh checkout of that commit. CSharpier and `dotnet format` see only `*.cs` files.
- **Order.** Each round runs every tool once, rotating which tool goes first. The first `--warmups` rounds are not recorded.
- **Quiet host.** Before each measured run, the benchmark waits until the 1-minute load average is at most `--max-load` × the number of CPUs (0.75 by default). It gives up after `--max-wait` minutes. `results.json` records the load average each run started at.
- **Wall-clock time.** Measured from process start to exit. The charts show the median of the measured runs.
- **Peak memory.** Each run is wrapped in `/usr/bin/time -l` on macOS (`-v` on Linux). That records the peak resident set size (RSS) of the largest process in the tool's process tree. The charts show the median of the measured runs. Without `/usr/bin/time`, as on Windows, only time is recorded.
- **Recorded context.** `results.json` stores the host (model, CPU, cores, memory, OS), the tool versions, the csff commit, the .NET SDK version, the settings, and every run's time, peak RSS, and exit code.

## Options

| Option | Description |
| -- | -- |
| `--render-only` | Redraw charts and update Markdown from `results.json` without measuring. |
| `--repos a,b@sha,c@HEAD` | Repositories under `github.com/dotnet`. A bare name uses its pinned commit, `@sha` a given commit, `@HEAD` the default branch's latest commit (default: all pinned repositories). |
| `--tools a,b` | Measure only these of `csff`, `csharpier`, and `dotnet-format`, keeping the others' results in `results.json` (default: all three). |
| `--runs N` | Measured runs per tool and repository (default: `5`). |
| `--warmups N` | Unrecorded warm-up rounds before the measured runs (default: `1`). |
| `--max-load F` | Start a measured run only once the 1-minute load average is at most `F` per CPU (default: `0.75`). |
| `--max-wait MINUTES` | Fail if the host stays busier than `--max-load` for this long (default: `30`). |
| `--csharpier-version V` | CSharpier version to install (default: `1.4.0`). |
| `--csff PATH` | Use an existing `csff` executable instead of building one. |
| `--readme PATH` | Markdown file containing `<!-- tool-comparison:start -->` / `<!-- tool-comparison:end -->` markers. Repeatable (default: root `README.md`). |
| `--no-readme` | Do not modify any Markdown files. |
| `--work DIR` | Directory for cloned repositories and installed tools (default: `out/tool-comparison.noindex`). |
| `--output DIR` | Directory for `results.json` and SVG charts (default: `results`). |
