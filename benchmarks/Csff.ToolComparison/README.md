# Csff.ToolComparison

Benchmarks `csff` against CSharpier and `dotnet format whitespace` across pinned `dotnet/*` commits, writes [`results/results.json`](results/results.json) and light/dark SVG charts ([`time-light.svg`](results/time-light.svg), [`memory-light.svg`](results/memory-light.svg)), and updates [`README.md`](../../README.md).

## Usage

Run the full benchmark (builds `csff` with Native AOT, fetches pinned commits, measures, renders charts, and updates `README.md`):

```sh
dotnet run -c Release --project benchmarks/Csff.ToolComparison
```

Re-measure only `csff` and keep the other tools' numbers from `results.json`:

```sh
dotnet run -c Release --project benchmarks/Csff.ToolComparison -- --tools csff
```

Redraw the charts and update `README.md` from existing `results.json` without measuring:

```sh
dotnet run -c Release --project benchmarks/Csff.ToolComparison -- --render-only
```

## Methodology

Each repository is a shallow clone of a commit pinned in `pinnedRepositories` ([`Measure.fs`](Measure.fs)) and reset with `git reset --hard && git clean -fdx` before every run. CSharpier and `dotnet format` are restricted to `*.cs` files.

Each round runs every selected tool once, rotating the order across rounds; the first `--warmups` rounds are discarded. Before each measured run, the runner waits until the 1-minute load average is at most `--max-load` × CPU count (failing after `--max-wait` minutes).

Wall-clock time is measured from process start to exit. Peak resident set size (RSS) is read from `/usr/bin/time -l` on macOS/BSD or `/usr/bin/time -v` on Linux; where `/usr/bin/time` is unavailable (such as Windows), only wall-clock time is recorded. Charts plot the median of the measured runs, and `results.json` stores the host info, tool versions, csff commit, settings, and per-run values.

## Options

| Option | Description |
| -- | -- |
| `--render-only` | Redraw charts and update Markdown from `results.json` without measuring. |
| `--repos a,b@sha,c@HEAD` | Repositories under `github.com/dotnet`: bare name (pinned commit), `@sha`, or `@HEAD` (default: all pinned repositories). |
| `--tools a,b` | Measure only these of `csff`, `csharpier`, and `dotnet-format`, keeping the others from `results.json` (default: all three). |
| `--runs N` | Measured runs per tool and repository (default: `5`). |
| `--warmups N` | Unrecorded warm-up rounds before measured runs (default: `1`). |
| `--max-load F` | Wait until the 1-minute load average is at most `F` per CPU before each measured run (default: `0.75`). |
| `--max-wait MINUTES` | Fail if the host stays above `--max-load` for this long (default: `30`). |
| `--csharpier-version V` | CSharpier version to install (default: `1.4.0`). |
| `--csff PATH` | Use an existing `csff` executable instead of building one. |
| `--readme PATH` | Markdown file containing `<!-- tool-comparison:start -->` / `<!-- tool-comparison:end -->` markers. Repeatable (default: root `README.md`). |
| `--no-readme` | Do not modify any Markdown files. |
| `--work DIR` | Directory for cloned repositories and installed tools (default: `out/tool-comparison.noindex`). |
| `--output DIR` | Directory for `results.json` and SVG charts (default: `results`). |
