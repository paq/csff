module Csff.ToolComparison.Program

open System
open System.Globalization
open System.IO
open System.Text.Json.Nodes
open Csff.ToolComparison.Shared

let private usage =
    "Usage: dotnet run -c Release --project benchmarks/Csff.ToolComparison -- [options]\n\
\n\
  Builds csff with Native AOT and measures csff, CSharpier and dotnet format whitespace\n\
  formatting dotnet/* repositories at pinned commits in place, resetting each clone before\n\
  every run. Each measured run waits until the host is quiet and records wall-clock time and\n\
  peak resident set size (from /usr/bin/time). Writes results.json and a light and a dark SVG\n\
  chart of each, then puts them in README.md, replacing whatever sits between these lines:\n\
\n\
    <!-- tool-comparison:start -->\n\
    <!-- tool-comparison:end -->\n\
\n\
  --repos a,b@sha,c@HEAD   repositories under github.com/dotnet, each at its pinned commit,\n\
                           the given commit, or the latest commit (default: runtime, roslyn,\n\
                           aspnetcore, efcore, maui, winforms, wpf, BenchmarkDotNet)\n\
  --tools a,b              measure only these of csff, csharpier and dotnet-format, keeping\n\
                           the others' numbers from results.json (default: all three)\n\
  --runs N                 measured runs per tool and repository (default: 5)\n\
  --warmups N              unmeasured runs first (default: 1)\n\
  --max-load F             start a measured run only once the 1-minute load average is at\n\
                           most F per CPU (default: 0.75)\n\
  --max-wait MINUTES       give up when the host stays busier than that (default: 30)\n\
  --work DIR               clones and tools (default: out/tool-comparison.noindex)\n\
  --output DIR             results and charts (default: results beside the project)\n\
  --csff PATH              measure this csff executable instead of building one\n\
  --csharpier-version V    the CSharpier version to install (default: 1.4.0)\n\
  --readme PATH            a Markdown file with the markers; repeat for more files\n\
                           (default: README.md at the repository root)\n\
  --no-readme              leave Markdown files alone\n\
  --render-only            redraw the charts and README from results.json without measuring\n"

[<EntryPoint>]
let main argv =
    let root = repositoryRoot ()

    let mutable settings: Measure.Settings =
        {
            Repositories =
                Measure.pinnedRepositories
                |> Array.map (fun (name, commit) -> name, Some commit)
            Tools = tools
            Runs = 5
            Warmups = 1
            Work = Path.Combine(root, "out", "tool-comparison.noindex")
            Output = Path.Combine(projectDirectory (), "results")
            Csff = None
            CSharpierVersion = "1.4.0"
            MaxLoad = 0.75
            MaxWaitMinutes = 30.0
        }

    let mutable renderOnly = false
    let mutable readmes: string list = []
    let mutable noReadme = false
    let mutable error = null
    let mutable index = 0

    let count (text: string) =
        match Int32.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture) with
        | true, value -> Some value
        | _ -> None

    let number (text: string) =
        match Double.TryParse(text, NumberStyles.Float, CultureInfo.InvariantCulture) with
        | true, value when Double.IsFinite value && value > 0.0 -> Some value
        | _ -> None

    let list (text: string) =
        text.Split(',', StringSplitOptions.RemoveEmptyEntries ||| StringSplitOptions.TrimEntries)

    let takesValue =
        set
            [
                "--repos"
                "--tools"
                "--max-load"
                "--max-wait"
                "--runs"
                "--warmups"
                "--work"
                "--output"
                "--csff"
                "--csharpier-version"
                "--readme"
            ]

    while isNull error && index < argv.Length do
        let flag = argv[index]

        if takesValue.Contains flag && index + 1 < argv.Length then
            let value = argv[index + 1]
            index <- index + 2

            match flag with
            | "--repos" ->
                let parsed = list value |> Array.map Measure.parseRepository

                if Array.isEmpty parsed then
                    error <- "--repos takes at least one repository name."
                else
                    match
                        parsed
                        |> Array.tryPick (function
                            | Error message -> Some message
                            | Ok _ -> None)
                    with
                    | Some message -> error <- message
                    | None ->
                        settings <-
                            { settings with
                                Repositories =
                                    parsed
                                    |> Array.choose (function
                                        | Ok repo -> Some repo
                                        | Error _ -> None)
                            }
            | "--tools" ->
                let keys = list value

                if Array.isEmpty keys then
                    error <- "--tools takes at least one of csff, csharpier and dotnet-format."
                else
                    match
                        keys
                        |> Array.tryFind (fun key ->
                            not (tools |> Array.exists (fun tool -> tool.Key = key)))
                    with
                    | Some key ->
                        error <- $"--tools takes csff, csharpier and dotnet-format, not {key}."
                    | None ->
                        settings <-
                            { settings with
                                Tools =
                                    tools |> Array.filter (fun tool -> Array.contains tool.Key keys)
                            }
            | "--max-load" ->
                match number value with
                | Some load -> settings <- { settings with MaxLoad = load }
                | None -> error <- "--max-load takes a positive number."
            | "--max-wait" ->
                match number value with
                | Some minutes ->
                    settings <-
                        { settings with
                            MaxWaitMinutes = minutes
                        }
                | None -> error <- "--max-wait takes a positive number of minutes."
            | "--runs" ->
                match count value with
                | Some runs when runs > 0 -> settings <- { settings with Runs = runs }
                | _ -> error <- "--runs takes a positive integer."
            | "--warmups" ->
                match count value with
                | Some warmups -> settings <- { settings with Warmups = warmups }
                | None -> error <- "--warmups takes a non-negative integer."
            | "--work" ->
                settings <-
                    { settings with
                        Work = Path.GetFullPath value
                    }
            | "--output" ->
                settings <-
                    { settings with
                        Output = Path.GetFullPath value
                    }
            | "--csff" ->
                settings <-
                    { settings with
                        Csff = Some(Path.GetFullPath value)
                    }
            | "--readme" -> readmes <- Path.GetFullPath value :: readmes
            | "--csharpier-version" ->
                settings <-
                    { settings with
                        CSharpierVersion = value
                    }
            | _ -> ()
        else
            index <- index + 1

            match flag with
            | "--render-only" -> renderOnly <- true
            | "--no-readme" -> noReadme <- true
            | "--help"
            | "-h" -> error <- ""
            | argument -> error <- "Unexpected argument " + argument + "."

    match error with
    | null ->
        let targets =
            if noReadme then
                []
            elif List.isEmpty readmes then
                [ Path.Combine(root, "README.md") ]
            else
                List.rev readmes

        try
            let results =
                if renderOnly then
                    JsonNode.Parse(File.ReadAllText(Path.Combine(settings.Output, "results.json")))
                else
                    Measure.run settings :> JsonNode

            Chart.write results settings.Output

            for readme in targets do
                Readme.update results settings.Output readme

            0
        with failure ->
            eprintfn "%s" failure.Message
            1
    | "" ->
        printf "%s" usage
        0
    | message ->
        eprintfn "%s\n\n%s" message usage
        2
