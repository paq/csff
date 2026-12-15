module Csff.ToolComparison.Chart

open System
open System.Globalization
open System.IO
open System.Text
open System.Text.Json.Nodes
open System.Text.RegularExpressions
open Csff.ToolComparison.Shared

let width = 840

/// One measurement the charts compare the tools on.
[<NoComparison; NoEquality>]
type Metric =
    {
        /// The chart files are `{Name}-light.svg` and `{Name}-dark.svg`.
        Name: string
        Title: string
        Subtitle: string
        /// Describes the measurement in the chart's text alternative.
        Measures: string
        Method: string
        /// The measured value in base units (seconds or bytes).
        Value: JsonNode -> Tool -> float option
        Format: float -> string
        /// Picks the axis unit from the largest value: a divisor and its name.
        Unit: float -> float * string
        AxisLabel: string -> string
        Worse: string
        Better: string
    }

let time =
    {
        Name = "time"
        Title = "Time to format C# in dotnet/* repositories"
        Subtitle = "Median wall-clock time to format every .cs file in place. Lower is better."
        Measures = "Median wall-clock seconds to format"
        Method = "Wall-clock time"
        Value = medianSeconds
        Format = formatSeconds
        Unit = fun _ -> 1.0, "s"
        AxisLabel = fun unit -> $"Wall-clock time ({unit})"
        Worse = "slower"
        Better = "faster"
    }

let memory =
    {
        Name = "memory"
        Title = "Peak memory to format C# in dotnet/* repositories"
        Subtitle =
            "Median peak resident set size (RSS) while formatting every .cs file in place. Lower is better."
        Measures = "Median peak resident set size while formatting"
        Method = "Peak RSS from /usr/bin/time"
        Value = peakBytes
        Format = formatBytes
        Unit =
            fun maximum ->
                if maximum >= 2.0 * 1073741824.0 then
                    1073741824.0, "GB"
                else
                    1048576.0, "MB"
        AxisLabel = fun unit -> $"Peak resident set size ({unit})"
        Worse = "more"
        Better = "less"
    }

let metrics = [ time; memory ]

let lightFile (metric: Metric) = metric.Name + "-light.svg"
let darkFile (metric: Metric) = metric.Name + "-dark.svg"

[<NoComparison>]
type private Theme =
    {
        Series: string array
        Primary: string
        Secondary: string
        Muted: string
        Grid: string
        Baseline: string
    }

let private light =
    {
        Series = [| "#2a78d6"; "#eb6834"; "#1baf7a" |]
        Primary = "#1f2328"
        Secondary = "#52514e"
        Muted = "#6e6d68"
        Grid = "#e1e0d9"
        Baseline = "#c3c2b7"
    }

let private dark =
    {
        Series = [| "#3987e5"; "#d95926"; "#199e70" |]
        Primary = "#f0efec"
        Secondary = "#c3c2b7"
        Muted = "#9a9890"
        Grid = "#2c2c2a"
        Baseline = "#45443f"
    }

let private ratio (value: float) =
    if value < 10.0 then
        sprintf "%.1f×" value
    else
        sprintf "%.0f×" value

let private niceStep (maximum: float) =
    if maximum <= 0.0 then
        1.0
    else
        let raw = maximum / 5.0
        let magnitude = Math.Pow(10.0, Math.Floor(Math.Log10 raw))
        let residual = raw / magnitude

        let factor =
            if residual <= 1.0 then 1.0
            elif residual <= 2.0 then 2.0
            elif residual <= 2.5 then 2.5
            elif residual <= 5.0 then 5.0
            else 10.0

        factor * magnitude

let private tick (unit: string) (value: float) =
    let number = Math.Round(value, 6).ToString("0.######", CultureInfo.InvariantCulture)
    $"{number} {unit}"

let private render (metric: Metric) (results: JsonNode) (theme: Theme) =
    let width = float width
    let margin = 24.0
    let plotLeft = 224.0
    let plotRight = width - 136.0
    let plotWidth = plotRight - plotLeft
    let barHeight = 12.0
    let barGap = 3.0
    let rowHeight = 64.0
    let plotTop = 104.0
    let repositories = repositoriesBySize results

    let value repository tool = metric.Value repository tool

    let largest =
        repositories
        |> Seq.collect (fun repository -> tools |> Seq.choose (value repository))
        |> Seq.fold max 0.0

    let divisor, unit = metric.Unit largest
    let maximum = largest / divisor

    let barLabel (repository: JsonNode) (index: int) (measured: float) =
        match value repository tools[0] with
        | Some reference when index > 0 && reference > 0.0 && measured > 0.0 ->
            let comparison =
                if measured >= reference then
                    $"{ratio (measured / reference)} {metric.Worse}"
                else
                    $"{ratio (reference / measured)} {metric.Better}"

            $"{metric.Format measured} · {comparison}"
        | _ -> metric.Format measured

    // Widen the axis until every bar's label ends inside the chart, at about 6.5 px a
    // character of 11 px text.
    let room = width - margin - plotLeft - 6.0

    let needed =
        repositories
        |> Seq.collect (fun repository ->
            tools
            |> Seq.indexed
            |> Seq.choose (fun (index, tool) ->
                value repository tool
                |> Option.map (fun measured ->
                    let labelWidth = float (barLabel repository index measured).Length * 6.5
                    measured / divisor * plotWidth / Math.Max(1.0, room - labelWidth))))
        |> Seq.fold max maximum

    let step = niceStep maximum
    let axisMaximum = Math.Max(step, Math.Ceiling(needed / step) * step)
    let plotBottom = plotTop + float repositories.Length * rowHeight
    let axis value = value / axisMaximum * plotWidth
    let scale value = axis (value / divisor)
    let svg = StringBuilder()
    let add (line: string) = svg.Append(line).Append('\n') |> ignore
    let machine = results["machine"]
    let versions = results["tools"]
    let settings = results["settings"]

    let cores = Regex.Replace(text machine "cores", @"^(\d+)\b(?!\s*cores)", "$1 cores")

    let machineLine =
        [
            text machine "model"
            text machine "cpu"
            cores
            text machine "memory" + " RAM"
            text machine "os"
        ]
        |> List.filter (fun part -> part.Trim().Length > 0 && part <> " RAM")
        |> fun parts -> "Machine: " + String.Join(", ", parts)

    let csffVersion = text versions "csff"
    let csharpierVersion = text versions "csharpier"
    let formatVersion = text versions "dotnet-format"
    let sdkVersion = text versions "dotnet-sdk"

    let toolLine =
        $"Tools: csff {csffVersion} (Native AOT), CSharpier {csharpierVersion}, "
        + $"dotnet format {formatVersion}, .NET SDK {sdkVersion}"

    let runs = settings["runs"].GetValue<int>()
    let warmups = settings["warmups"].GetValue<int>()
    let rounds = if warmups = 1 then "round" else "rounds"

    let checkoutLine =
        "Write mode on a clean checkout of each pinned commit every run, no cache, *.cs files only."

    let quiet =
        match settings["maxLoadPerCpu"] with
        | null -> ""
        | value ->
            $" Runs start once the 1-minute load average is at most {value.GetValue<float>()} per CPU."

    let methodLine =
        $"{metric.Method}: median of {runs} runs after {warmups} warm-up {rounds}.{quiet}"

    let stack =
        match settings["dotnetFormatThreadStackBytes"] with
        | null -> None
        | value -> Some(value.GetValue<int>() / (1024 * 1024))

    let skips =
        repositories
        |> Array.choose (fun repository ->
            match (toolResult repository "dotnet-format")["skipped"] with
            | null -> None
            | files ->
                let count = files.AsArray().Count
                let noun = if count = 1 then "file" else "files"
                Some $"""{count} {noun} in {text repository "name"}""")
        |> fun parts -> String.Join(" and ", parts)

    let noteLines =
        match stack, skips with
        | None, "" -> []
        | Some megabytes, "" ->
            [
                $"So that it finishes, dotnet format runs with a {megabytes} MB thread stack."
            ]
        | None, files -> [ $"dotnet format skips {files} that crash it." ]
        | Some megabytes, files ->
            [
                $"So that it finishes, dotnet format runs with a {megabytes} MB thread stack and skips "
                + $"{files} that crash it."
            ]

    let footerLines = [ machineLine; toolLine; checkoutLine; methodLine ] @ noteLines
    let footerTop = plotBottom + 60.0
    let height = footerTop + float footerLines.Length * 18.0 + 16.0

    let summary =
        repositories
        |> Seq.map (fun repository ->
            let parts =
                tools
                |> Seq.map (fun tool ->
                    match value repository tool with
                    | Some measured -> $"{tool.Label} {metric.Format measured}"
                    | None -> $"{tool.Label} failed")

            text repository "name" + ": " + String.Join(", ", parts))
        |> fun lines -> String.Join("; ", lines)

    add (
        sprintf
            "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"%.0f\" height=\"%.0f\" viewBox=\"0 0 %.0f %.0f\" role=\"img\" aria-labelledby=\"title desc\" font-family=\"-apple-system, BlinkMacSystemFont, 'Segoe UI', 'Noto Sans', Helvetica, Arial, sans-serif\">"
            width
            height
            width
            height
    )

    add
        $"<title id=\"title\">{escape metric.Title}: csff, CSharpier and dotnet format whitespace</title>"

    add
        $"<desc id=\"desc\">{escape metric.Measures}, lower is better. {escape summary}. {escape machineLine}.</desc>"

    add (
        sprintf
            "<text x=\"%.0f\" y=\"30\" font-size=\"16\" font-weight=\"600\" fill=\"%s\">%s</text>"
            margin
            theme.Primary
            (escape metric.Title)
    )

    add (
        sprintf
            "<text x=\"%.0f\" y=\"51\" font-size=\"12\" fill=\"%s\">%s</text>"
            margin
            theme.Secondary
            (escape metric.Subtitle)
    )

    let mutable legendX = margin

    for index, tool in Array.indexed tools do
        add (
            sprintf
                "<rect x=\"%.1f\" y=\"68\" width=\"10\" height=\"10\" rx=\"2\" fill=\"%s\"/>"
                legendX
                theme.Series[index]
        )

        add (
            sprintf
                "<text x=\"%.1f\" y=\"77\" font-size=\"12\" fill=\"%s\">%s</text>"
                (legendX + 16.0)
                theme.Secondary
                (escape tool.Label)
        )

        legendX <- legendX + 16.0 + float tool.Label.Length * 7.0 + 22.0

    for count in 0 .. int (Math.Round(axisMaximum / step)) do
        let value = float count * step
        let x = plotLeft + axis value

        add (
            sprintf
                "<line x1=\"%.1f\" y1=\"%.1f\" x2=\"%.1f\" y2=\"%.1f\" stroke=\"%s\" stroke-width=\"1\"/>"
                x
                plotTop
                x
                plotBottom
                (if value = 0.0 then theme.Baseline else theme.Grid)
        )

        add (
            sprintf
                "<text x=\"%.1f\" y=\"%.1f\" font-size=\"11\" fill=\"%s\" text-anchor=\"middle\">%s</text>"
                x
                (plotBottom + 18.0)
                theme.Muted
                (tick unit value)
        )

    add (
        sprintf
            "<text x=\"%.1f\" y=\"%.1f\" font-size=\"11\" fill=\"%s\" text-anchor=\"middle\">%s</text>"
            (plotLeft + plotWidth / 2.0)
            (plotBottom + 38.0)
            theme.Muted
            (escape (metric.AxisLabel unit))
    )

    for row, repository in Array.indexed repositories do
        let rowTop = plotTop + float row * rowHeight
        let center = rowTop + rowHeight / 2.0
        let files = repository["files"].GetValue<int>()

        add (
            sprintf
                "<text x=\"%.1f\" y=\"%.1f\" font-size=\"13\" fill=\"%s\" text-anchor=\"end\">%s</text>"
                (plotLeft - 14.0)
                (center - 2.0)
                theme.Primary
                (escape (text repository "name"))
        )

        add (
            sprintf
                "<text x=\"%.1f\" y=\"%.1f\" font-size=\"11\" fill=\"%s\" text-anchor=\"end\">%s .cs files</text>"
                (plotLeft - 14.0)
                (center + 14.0)
                theme.Muted
                (files.ToString("N0", CultureInfo.InvariantCulture))
        )

        let groupTop = center - (3.0 * barHeight + 2.0 * barGap) / 2.0

        for index, tool in Array.indexed tools do
            let y = groupTop + float index * (barHeight + barGap)

            match value repository tool with
            | Some measured ->
                let w = Math.Max(2.0, scale measured)
                let r = Math.Min(4.0, Math.Min(w / 2.0, barHeight / 2.0))

                add (
                    sprintf
                        "<path d=\"M%.1f %.1fH%.1fA%.1f %.1f 0 0 1 %.1f %.1fV%.1fA%.1f %.1f 0 0 1 %.1f %.1fH%.1fZ\" fill=\"%s\"/>"
                        plotLeft
                        y
                        (plotLeft + w - r)
                        r
                        r
                        (plotLeft + w)
                        (y + r)
                        (y + barHeight - r)
                        r
                        r
                        (plotLeft + w - r)
                        (y + barHeight)
                        plotLeft
                        theme.Series[index]
                )

                let label = barLabel repository index measured

                add (
                    sprintf
                        "<text x=\"%.1f\" y=\"%.1f\" font-size=\"11\" fill=\"%s\">%s</text>"
                        (plotLeft + w + 6.0)
                        (y + barHeight - 2.0)
                        theme.Secondary
                        (escape label)
                )
            | None ->
                add (
                    sprintf
                        "<text x=\"%.1f\" y=\"%.1f\" font-size=\"11\" font-style=\"italic\" fill=\"%s\">%s %s</text>"
                        (plotLeft + 6.0)
                        (y + barHeight - 2.0)
                        theme.Muted
                        (escape tool.Label)
                        (escape (missing repository tool))
                )

    add (
        sprintf
            "<line x1=\"%.1f\" y1=\"%.1f\" x2=\"%.1f\" y2=\"%.1f\" stroke=\"%s\" stroke-width=\"1\"/>"
            margin
            (footerTop - 16.0)
            (width - margin)
            (footerTop - 16.0)
            theme.Grid
    )

    for index, line in List.indexed footerLines do
        add (
            sprintf
                "<text x=\"%.1f\" y=\"%.1f\" font-size=\"11\" fill=\"%s\">%s</text>"
                margin
                (footerTop + float index * 18.0)
                theme.Secondary
                (escape line)
        )

    add "</svg>"
    svg.ToString()

let write (results: JsonNode) (output: string) =
    Directory.CreateDirectory output |> ignore

    for metric in metrics do
        for name, theme in [ lightFile metric, light; darkFile metric, dark ] do
            let path = Path.Combine(output, name)
            File.WriteAllText(path, render metric results theme, UTF8Encoding false)
            printfn "Wrote %s" path
