module Csff.ToolComparison.Measure

open System
open System.Collections.Generic
open System.Diagnostics
open System.Globalization
open System.IO
open System.Runtime.InteropServices
open System.Text.Json
open System.Text.Json.Nodes
open System.Text.RegularExpressions
open System.Threading
open Csff.ToolComparison.Shared

let pinnedRepositories =
    [|
        "runtime", "a33eebbe8e6cc76c22f30ac9b9f166ac6469d088"
        "roslyn", "c6dae7dd4f51cef1680c6b23ab614394d6989a69"
        "aspnetcore", "d7870e7ec8da214eb96f96f5512aad0d89bfef11"
        "efcore", "8859f78f10d013a06385c5817ab318414399f66f"
        "maui", "14c3ea206300852bd96d1504866f3b468901742d"
        "winforms", "b62951ba1586c89e30a199d41286817c86ecf649"
        "wpf", "d1100839f724d4feb24e80a1998486c9a027685e"
        "BenchmarkDotNet", "0970e24c04628716d06e3969294a4f770e6f661d"
    |]

let parseRepository (spec: string) =
    match spec.Split('@', 2) with
    | [| name; _ |] when String.IsNullOrEmpty name ->
        Error $"Invalid repository specification '{spec}'."
    | [| name; "HEAD" |] -> Ok(name, None)
    | [| _; commit |] when String.IsNullOrEmpty commit ->
        Error $"Missing commit in repository specification '{spec}'."
    | [| name; commit |] -> Ok(name, Some commit)
    | _ ->
        Ok(
            spec,
            pinnedRepositories
            |> Array.tryFind (fun (name, _) -> name = spec)
            |> Option.map snd
        )

let private dotnetFormatStackBytes = 64 * 1024 * 1024

let private dotnetFormatSkips =
    Map
        [
            "wpf",
            [
                "src/Microsoft.DotNet.Wpf/src/WpfGfx/codegen/mcg/generators/ManagedStruct.cs"
                "src/Microsoft.DotNet.Wpf/src/WpfGfx/codegen/mcg/helpers/CollectionHelper.cs"
            ]
        ]

[<NoComparison; NoEquality>]
type Settings =
    {
        Repositories: (string * string option) array
        Tools: Tool array
        Runs: int
        Warmups: int
        Work: string
        Output: string
        Csff: string option
        CSharpierVersion: string
        MaxLoad: float
        MaxWaitMinutes: float
    }

let private dotnetHost () =
    match Environment.GetEnvironmentVariable "DOTNET_HOST_PATH" with
    | null
    | "" -> "dotnet"
    | path -> path

let private startInfo (file: string) (arguments: string seq) (directory: string) =
    let start =
        ProcessStartInfo(file, WorkingDirectory = directory, UseShellExecute = false)

    for argument in arguments do
        start.ArgumentList.Add argument

    start

let private describe (file: string) (arguments: string seq) =
    file + " " + String.Join(" ", arguments)

let private read (file: string) (arguments: string list) (directory: string) =
    let start = startInfo file arguments directory
    start.RedirectStandardOutput <- true
    start.RedirectStandardError <- true
    use proc = Process.Start start
    let error = proc.StandardError.ReadToEndAsync()
    let text = proc.StandardOutput.ReadToEnd()
    proc.WaitForExit()
    error.Wait()

    if proc.ExitCode <> 0 then
        let stderr = error.Result.Trim()

        if stderr.Length > 0 then
            failwithf "%s exited with %d: %s" (describe file arguments) proc.ExitCode stderr
        else
            failwithf "%s exited with %d." (describe file arguments) proc.ExitCode

    text

let private tryRead (file: string) (arguments: string list) =
    try
        Some((read file arguments Environment.CurrentDirectory).Trim())
    with _ ->
        None

let private passThrough (file: string) (arguments: string list) (directory: string) =
    use proc = Process.Start(startInfo file arguments directory)
    proc.WaitForExit()

    if proc.ExitCode <> 0 then
        failwithf "%s exited with %d." (describe file arguments) proc.ExitCode

module private Native =
    [<DllImport("libc", EntryPoint = "getloadavg")>]
    extern int getloadavg(double[] values, int count)

let private loadAverage () =
    if OperatingSystem.IsWindows() then
        None
    else
        try
            let values = Array.zeroCreate<float> 3

            if Native.getloadavg (values, 3) >= 1 then
                Some values[0]
            else
                None
        with _ ->
            None

let private waitForQuiet (limit: float) (maxWait: TimeSpan) =
    let rec loop (watch: Stopwatch) (lowest: float) (reported: TimeSpan) (load: float) =
        if load <= limit then
            Some load
        elif watch.Elapsed > maxWait then
            failwithf
                "The 1-minute load average stayed above %.2f for %g minutes (lowest %.2f, now %.2f). Stop other work on this host, or pass --max-wait or --max-load."
                limit
                maxWait.TotalMinutes
                lowest
                load
        else
            let nextReport =
                if watch.Elapsed >= reported then
                    printfn
                        "  %s waiting for the 1-minute load average (%.2f, lowest %.2f) to fall to %.2f"
                        (DateTime.Now.ToString("yyyy-MM-dd HH:mm", CultureInfo.InvariantCulture))
                        load
                        lowest
                        limit

                    watch.Elapsed + TimeSpan.FromMinutes 10.0
                else
                    reported

            Thread.Sleep 5000

            match loadAverage () with
            | None -> None
            | Some current -> loop watch (min lowest current) nextReport current

    loadAverage ()
    |> Option.bind (fun first -> loop (Stopwatch.StartNew()) first TimeSpan.Zero first)

// `/usr/bin/time -l` reports bytes on macOS/BSD; GNU `/usr/bin/time -v` reports kilobytes.
[<NoComparison; NoEquality>]
type private PeakMemory =
    {
        Flag: string
        Pattern: Regex
        Multiplier: int64
    }

let private peakMemory =
    if not (File.Exists "/usr/bin/time") then
        None
    elif OperatingSystem.IsMacOS() || OperatingSystem.IsFreeBSD() then
        Some
            {
                Flag = "-l"
                Pattern = Regex(@"^\s*(\d+)\s+maximum resident set size\s*$")
                Multiplier = 1L
            }
    elif OperatingSystem.IsLinux() then
        Some
            {
                Flag = "-v"
                Pattern = Regex(@"^\s*Maximum resident set size \(kbytes\):\s*(\d+)\s*$")
                Multiplier = 1024L
            }
    else
        None

[<NoComparison>]
type private Outcome =
    {
        ExitCode: int
        Seconds: float
        PeakBytes: int64 option
        Tail: string list
    }

let private timed
    (file: string)
    (arguments: string list)
    (environment: (string * string) list)
    (directory: string)
    =
    let start =
        match peakMemory with
        | Some memory -> startInfo "/usr/bin/time" (memory.Flag :: file :: arguments) directory
        | None -> startInfo file arguments directory

    for name, value in environment do
        start.Environment[name] <- value

    start.RedirectStandardOutput <- true
    start.RedirectStandardError <- true
    let tail = Queue<string>()
    let gate = obj ()
    let mutable peak = None

    let receive (fromStderr: bool) (line: string) =
        if not (isNull line) then
            lock gate (fun () ->
                let matchedPeak =
                    if fromStderr then
                        match peakMemory with
                        | Some memory ->
                            let matched = memory.Pattern.Match line

                            if matched.Success then
                                let value =
                                    Int64.Parse(
                                        matched.Groups[1].Value,
                                        CultureInfo.InvariantCulture
                                    )

                                peak <- Some(value * memory.Multiplier)
                                true
                            else
                                false
                        | None -> false
                    else
                        false

                if not matchedPeak then
                    tail.Enqueue line

                    if tail.Count > 200 then
                        tail.Dequeue() |> ignore)

    use proc = new Process(StartInfo = start)
    proc.OutputDataReceived.Add(fun event -> receive false event.Data)
    proc.ErrorDataReceived.Add(fun event -> receive true event.Data)
    let watch = Stopwatch.StartNew()
    proc.Start() |> ignore
    proc.BeginOutputReadLine()
    proc.BeginErrorReadLine()
    proc.WaitForExit()
    watch.Stop()

    {
        ExitCode = proc.ExitCode
        Seconds = watch.Elapsed.TotalSeconds
        PeakBytes = lock gate (fun () -> peak)
        Tail = lock gate (fun () -> List.ofSeq tail)
    }

let private median (values: float list) =
    let sorted = List.sort values |> Array.ofList
    let middle = sorted.Length / 2

    if sorted.Length % 2 = 1 then
        sorted[middle]
    else
        (sorted[middle - 1] + sorted[middle]) / 2.0

let private gigabytes (bytes: int64) =
    sprintf "%.0f GB" (float bytes / bytesPerGiB)

let private machine () =
    let os = RuntimeInformation.OSDescription
    let memory = GC.GetGCMemoryInfo().TotalAvailableMemoryBytes |> gigabytes
    let processors = string Environment.ProcessorCount

    let model, cpu, cores, memory, os =
        if OperatingSystem.IsMacOS() then
            let profile =
                tryRead "system_profiler" [ "SPHardwareDataType" ] |> Option.defaultValue ""

            let field (name: string) =
                let matched =
                    Regex.Match(
                        profile,
                        @"^\s*" + Regex.Escape name + @":\s*(.+)$",
                        RegexOptions.Multiline
                    )

                if matched.Success then
                    matched.Groups[1].Value.Trim()
                else
                    ""

            let chip =
                match field "Chip" with
                | "" -> field "Processor Name"
                | chip -> chip

            let version = tryRead "sw_vers" [ "-productVersion" ] |> Option.defaultValue ""

            field "Model Name",
            chip,
            (match field "Total Number of Cores" with
             | "" -> processors
             | cores -> cores),
            (match field "Memory" with
             | "" -> memory
             | value -> value),
            "macOS " + version
        elif OperatingSystem.IsLinux() then
            let lines (path: string) =
                if File.Exists path then File.ReadAllLines path else [||]

            let cpu =
                lines "/proc/cpuinfo"
                |> Array.tryFind (fun line ->
                    line.StartsWith("model name", StringComparison.Ordinal))
                |> Option.map (fun line -> line.Substring(line.IndexOf(':') + 1).Trim())
                |> Option.defaultValue ""

            let release =
                lines "/etc/os-release"
                |> Array.tryFind (fun line ->
                    line.StartsWith("PRETTY_NAME=", StringComparison.Ordinal))
                |> Option.map (fun line -> line.Substring(12).Trim('"'))
                |> Option.defaultValue os

            let product =
                lines "/sys/devices/virtual/dmi/id/product_name"
                |> Array.tryHead
                |> Option.defaultValue ""

            product.Trim(), cpu, processors, memory, release
        else
            let cpu =
                if OperatingSystem.IsWindows() then
                    match
                        Microsoft.Win32.Registry.GetValue(
                            @"HKEY_LOCAL_MACHINE\HARDWARE\DESCRIPTION\System\CentralProcessor\0",
                            "ProcessorNameString",
                            (null: obj)
                        )
                    with
                    | :? string as name -> name.Trim()
                    | _ -> ""
                else
                    ""

            "", cpu, processors, memory, os

    let node = JsonObject()
    node["model"] <- JsonValue.Create model
    node["cpu"] <- JsonValue.Create cpu
    node["cores"] <- JsonValue.Create cores
    node["memory"] <- JsonValue.Create memory
    node["os"] <- JsonValue.Create os
    node["architecture"] <- JsonValue.Create(string RuntimeInformation.OSArchitecture)
    node

let private versionPrefix (text: string) =
    let matched = Regex.Match(text, @"\d+(\.\d+)+")
    if matched.Success then matched.Value else text.Trim()

let private csffVersion (root: string) =
    let project =
        File.ReadAllText(Path.Combine(root, "src", "Csff.Cli", "Csff.Cli.fsproj"))

    Regex.Match(project, "<CsffBaseVersion>(.*?)</CsffBaseVersion>").Groups[1].Value

let private csharpOnlyIgnore = "*\n!*/\n!*.cs\n"

let private buildCsff (root: string) =
    printfn "Building csff with Native AOT"

    passThrough
        (dotnetHost ())
        [ "build"; Path.Combine(root, "csff.slnx"); "-t:Native"; "--nologo"; "-v:q" ]
        root

    let executable =
        Path.Combine(
            root,
            "out",
            "csff",
            "bin",
            (if OperatingSystem.IsWindows() then
                 "Csff.Cli.exe"
             else
                 "Csff.Cli")
        )

    if not (File.Exists executable) then
        failwithf "Building csff left no executable at %s." executable

    executable

let private csffCommit (root: string) =
    match tryRead "git" [ "-C"; root; "rev-parse"; "HEAD" ] with
    | None -> ""
    | Some commit ->
        match tryRead "git" [ "-C"; root; "status"; "--porcelain"; "--"; "src" ] with
        | Some "" -> commit
        | _ -> commit + "-dirty"

let private checkout (work: string) (name: string) (commit: string option) =
    let directory = Path.Combine(work, "repos", name)

    if not (Directory.Exists(Path.Combine(directory, ".git"))) then
        Directory.CreateDirectory directory |> ignore
        read "git" [ "init"; "--quiet" ] directory |> ignore

        read "git" [ "remote"; "add"; "origin"; $"https://github.com/dotnet/{name}.git" ] directory
        |> ignore

    let head =
        try
            Some((read "git" [ "rev-parse"; "HEAD" ] directory).Trim())
        with _ ->
            None

    match commit, head with
    | Some wanted, Some current when current.Equals(wanted, StringComparison.OrdinalIgnoreCase) ->
        ()
    | _ ->
        let target = commit |> Option.defaultValue "HEAD"
        printfn "Fetching dotnet/%s at %s" name target

        passThrough "git" [ "fetch"; "--depth"; "1"; "--no-tags"; "origin"; target ] directory

        read "git" [ "checkout"; "--quiet"; "--force"; "--detach"; "FETCH_HEAD" ] directory
        |> ignore

    directory

let private csharpFiles (directory: string) =
    (read "git" [ "ls-files"; "-z"; "--"; "*.cs" ] directory)
        .Split('\000', StringSplitOptions.RemoveEmptyEntries)
        .Length

let private restore (directory: string) =
    read "git" [ "reset"; "--hard"; "--quiet" ] directory |> ignore
    read "git" [ "clean"; "-fdxq" ] directory |> ignore

let private installCSharpier (root: string) (work: string) (version: string) =
    let directory = Path.Combine(work, "tools", "csharpier-" + version)

    let executable =
        Path.Combine(
            directory,
            (if OperatingSystem.IsWindows() then
                 "csharpier.exe"
             else
                 "csharpier")
        )

    if not (File.Exists executable) then
        passThrough
            (dotnetHost ())
            [
                "tool"
                "install"
                "csharpier"
                "--version"
                version
                "--tool-path"
                directory
            ]
            root

    executable

let private array (values: 'T seq) =
    let list = JsonArray()

    for value in values do
        list.Add(JsonValue.Create value)

    list

let private resultsPath (settings: Settings) =
    Path.Combine(settings.Output, "results.json")

let private ensureObject (parent: JsonObject) (key: string) =
    match parent[key] with
    | :? JsonObject as existing -> existing
    | _ ->
        let fresh = JsonObject()
        parent[key] <- fresh
        fresh

let private startingResults (settings: Settings) =
    if settings.Tools.Length = tools.Length then
        JsonObject()
    else
        let path = resultsPath settings

        if not (File.Exists path) then
            failwithf
                "--tools measures only some tools and adds them to %s, which does not exist."
                path

        JsonNode.Parse(File.ReadAllText path).AsObject()

let run (settings: Settings) =
    let root = repositoryRoot ()
    let work = Path.GetFullPath settings.Work
    Directory.CreateDirectory work |> ignore

    let measuring key =
        settings.Tools |> Array.exists (fun tool -> tool.Key = key)

    let csff =
        match settings.Csff with
        | Some path when File.Exists path -> path
        | Some path -> failwithf "No csff executable at %s." path
        | None when measuring "csff" -> buildCsff root
        | None -> ""

    let ignoreFile = Path.Combine(work, "csharpier-csharp-only.ignore")

    let csharpier =
        if measuring "csharpier" then
            File.WriteAllText(ignoreFile, csharpOnlyIgnore)
            installCSharpier root work settings.CSharpierVersion
        else
            ""

    let dotnet = dotnetHost ()

    if peakMemory.IsNone then
        eprintfn "No /usr/bin/time with peak memory reporting here; recording wall time only."

    let dotnetFormatEnvironment =
        [
            "DOTNET_Thread_DefaultStackSize",
            dotnetFormatStackBytes.ToString("X", CultureInfo.InvariantCulture)
        ]

    let skipped (tool: Tool) (name: string) =
        if tool.Key = "dotnet-format" then
            Map.tryFind name dotnetFormatSkips |> Option.defaultValue []
        else
            []

    let command (tool: Tool) (name: string) (repository: string) =
        match tool.Key with
        | "csff" -> csff, [ "--no-cache"; repository ], []
        | "csharpier" ->
            csharpier,
            [ "format"; repository; "--no-msbuild-check"; "--ignore-path"; ignoreFile ],
            []
        | _ ->
            let exclude =
                match skipped tool name with
                | [] -> []
                | files -> "--exclude" :: files

            dotnet,
            [ "format"; "whitespace"; repository; "--folder"; "--include"; "**/*.cs" ]
            @ exclude,
            dotnetFormatEnvironment

    let results = startingResults settings
    let today = DateTime.UtcNow.ToString("yyyy-MM-dd", CultureInfo.InvariantCulture)
    results["date"] <- JsonValue.Create today
    results["machine"] <- machine ()

    let toolVersions = ensureObject results "tools"
    let dates = ensureObject results "dates"

    for tool in settings.Tools do
        dates[tool.Key] <- JsonValue.Create today

        match tool.Key with
        | "csff" ->
            toolVersions["csff"] <- JsonValue.Create(csffVersion root)
            toolVersions["csffCommit"] <- JsonValue.Create(csffCommit root)
        | "csharpier" ->
            toolVersions["csharpier"] <-
                JsonValue.Create((read csharpier [ "--version" ] work).Trim() |> versionPrefix)
        | _ ->
            toolVersions["dotnet-format"] <-
                JsonValue.Create((read dotnet [ "format"; "--version" ] work) |> versionPrefix)

            toolVersions["dotnet-sdk"] <-
                JsonValue.Create((read dotnet [ "--version" ] work).Trim())

    let maxWait = TimeSpan.FromMinutes settings.MaxWaitMinutes
    let loadLimit = settings.MaxLoad * float Environment.ProcessorCount
    let options = JsonObject()
    options["runs"] <- JsonValue.Create settings.Runs
    options["warmups"] <- JsonValue.Create settings.Warmups
    options["dotnetFormatThreadStackBytes"] <- JsonValue.Create dotnetFormatStackBytes
    options["maxLoadPerCpu"] <- JsonValue.Create settings.MaxLoad

    options["peakMemory"] <-
        JsonValue.Create(
            match peakMemory with
            | Some memory -> "/usr/bin/time " + memory.Flag
            | None -> "none"
        )

    results["settings"] <- options

    let repositories =
        match results["repositories"] with
        | :? JsonArray as existing -> existing
        | _ ->
            let fresh = JsonArray()
            results["repositories"] <- fresh
            fresh

    let save () =
        Directory.CreateDirectory settings.Output |> ignore

        File.WriteAllText(
            resultsPath settings,
            results.ToJsonString(JsonSerializerOptions(WriteIndented = true, NewLine = "\n"))
            + "\n"
        )

    for name, pinned in settings.Repositories do
        let directory = checkout work name pinned
        restore directory
        let files = csharpFiles directory
        let commit = (read "git" [ "rev-parse"; "HEAD" ] directory).Trim()
        printfn "dotnet/%s at %s: %d tracked .cs files" name commit[..9] files

        let entry =
            match repositories |> Seq.tryFind (fun node -> text node "name" = "dotnet/" + name) with
            | Some(:? JsonObject as existing) ->
                if text existing "commit" <> commit then
                    failwithf
                        "dotnet/%s is at %s in results.json, not %s; measure every tool again."
                        name
                        (text existing "commit")
                        commit

                existing
            | _ ->
                if settings.Tools.Length <> tools.Length then
                    failwithf "dotnet/%s is not in results.json yet; measure every tool." name

                let fresh = JsonObject()
                fresh["name"] <- JsonValue.Create("dotnet/" + name)
                fresh["commit"] <- JsonValue.Create commit
                fresh["files"] <- JsonValue.Create files
                fresh["tools"] <- JsonObject()
                repositories.Add fresh
                fresh

        let seconds = Dictionary<string, ResizeArray<float>>()
        let peaks = Dictionary<string, ResizeArray<int64>>()
        let loads = Dictionary<string, ResizeArray<float>>()
        let exits = Dictionary<string, ResizeArray<int>>()
        let reported = Dictionary<string, string>()
        let failures = Dictionary<string, string>()

        for tool in settings.Tools do
            seconds[tool.Key] <- ResizeArray()
            peaks[tool.Key] <- ResizeArray()
            loads[tool.Key] <- ResizeArray()
            exits[tool.Key] <- ResizeArray()

        let rounds = settings.Warmups + settings.Runs
        let order = settings.Tools

        for round in 0 .. rounds - 1 do
            for offset in 0 .. order.Length - 1 do
                let tool = order[(round + offset) % order.Length]

                if not (failures.ContainsKey tool.Key) then
                    restore directory
                    let measured = round >= settings.Warmups

                    let load = if measured then waitForQuiet loadLimit maxWait else None

                    let file, arguments, environment = command tool name directory
                    let outcome = timed file arguments environment work

                    let label =
                        if measured then
                            $"run {round - settings.Warmups + 1}/{settings.Runs}"
                        else
                            "warm-up"

                    let memory =
                        match outcome.PeakBytes with
                        | Some bytes -> formatBytes (float bytes)
                        | None -> "-"

                    printfn
                        "  %-26s %-10s %8.2f s %9s  exit %d"
                        tool.Label
                        label
                        outcome.Seconds
                        memory
                        outcome.ExitCode

                    if not (List.contains outcome.ExitCode tool.Accepted) then
                        failures[tool.Key] <- $"exit {outcome.ExitCode}"
                        eprintfn "  %s failed on dotnet/%s:" tool.Label name

                        for line in outcome.Tail |> List.rev |> List.truncate 50 |> List.rev do
                            eprintfn "    %s" line
                    else
                        outcome.Tail
                        |> List.tryPick (fun line ->
                            let matched = tool.Summary.Match line
                            if matched.Success then Some matched.Value else None)
                        |> Option.iter (fun summary -> reported[tool.Key] <- summary)

                        if measured then
                            seconds[tool.Key].Add outcome.Seconds
                            exits[tool.Key].Add outcome.ExitCode

                            outcome.PeakBytes
                            |> Option.iter (fun bytes -> peaks[tool.Key].Add bytes)

                            load |> Option.iter (fun value -> loads[tool.Key].Add value)

        restore directory
        let measured = entry["tools"].AsObject()

        for tool in settings.Tools do
            let node = JsonObject()

            match failures.TryGetValue tool.Key with
            | true, failure -> node["failure"] <- JsonValue.Create failure
            | _ ->
                node["median"] <- JsonValue.Create(median (List.ofSeq seconds[tool.Key]))

                if peaks[tool.Key].Count > 0 then
                    let bytes = peaks[tool.Key] |> Seq.map float |> List.ofSeq |> median
                    node["peakBytes"] <- JsonValue.Create(int64 (Math.Round bytes))

            node["seconds"] <-
                array (seconds[tool.Key] |> Seq.map (fun value -> Math.Round(value, 4)))

            if peaks[tool.Key].Count > 0 then
                node["peakBytesRuns"] <- array peaks[tool.Key]

            if loads[tool.Key].Count > 0 then
                node["loadAverages"] <-
                    array (loads[tool.Key] |> Seq.map (fun value -> Math.Round(value, 2)))

            node["exitCodes"] <- array exits[tool.Key]

            match reported.TryGetValue tool.Key with
            | true, summary -> node["summary"] <- JsonValue.Create summary
            | _ -> ()

            match skipped tool name with
            | [] -> ()
            | files -> node["skipped"] <- array files

            measured[tool.Key] <- node

        save ()

    results
