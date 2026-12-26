module Csff.ToolComparison.Shared

open System
open System.Globalization
open System.IO
open System.Reflection
open System.Text.Json.Nodes
open System.Text.RegularExpressions

[<NoComparison; NoEquality>]
type Tool =
    {
        Key: string
        Label: string
        Accepted: int list
        Summary: Regex
    }

let tools =
    [|
        {
            Key = "csff"
            Label = "csff"
            Accepted = [ 0; 1; 3 ]
            Summary = Regex(@"Formatted (\d+) C# files")
        }
        {
            Key = "csharpier"
            Label = "CSharpier"
            Accepted = [ 0; 1 ]
            Summary = Regex(@"Formatted (\d+) files")
        }
        {
            Key = "dotnet-format"
            Label = "dotnet format whitespace"
            Accepted = [ 0 ]
            Summary = Regex(@"Formatted (\d+) of (\d+) files")
        }
    |]

let projectDirectory () =
    Assembly.GetExecutingAssembly().GetCustomAttributes<AssemblyMetadataAttribute>()
    |> Seq.tryFind (fun attribute -> attribute.Key = "ProjectDirectory")
    |> Option.map (fun attribute -> attribute.Value)
    |> Option.defaultValue Environment.CurrentDirectory

let repositoryRoot () =
    Path.GetFullPath(Path.Combine(projectDirectory (), "..", ".."))

let text (node: JsonNode) (name: string) =
    match node[name] with
    | null -> ""
    | value -> value.GetValue<string>()

let toolResult (repository: JsonNode) (key: string) : JsonNode =
    match repository["tools"] with
    | null -> null
    | measured -> measured[key]

let bytesPerMiB = 1048576.0
let bytesPerGiB = 1073741824.0

let private numeric (node: JsonNode) =
    let value = node.AsValue()

    match value.TryGetValue<float>() with
    | true, number -> number
    | _ ->
        match value.TryGetValue<int64>() with
        | true, number -> float number
        | _ -> float (value.GetValue<int>())

let private measurement (name: string) (repository: JsonNode) (tool: Tool) =
    match toolResult repository tool.Key with
    | null -> None
    | result ->
        match result[name] with
        | null -> None
        | value -> Some(numeric value)

let medianSeconds (repository: JsonNode) (tool: Tool) = measurement "median" repository tool

let peakBytes (repository: JsonNode) (tool: Tool) = measurement "peakBytes" repository tool

let repositoriesBySize (results: JsonNode) =
    results["repositories"].AsArray()
    |> Seq.map (fun node -> node)
    |> Seq.sortByDescending (fun node -> node["files"].GetValue<int>())
    |> Array.ofSeq

let formatSeconds (value: float) =
    if value < 1.0 then sprintf "%.2f s" value
    elif value < 10.0 then sprintf "%.1f s" value
    else sprintf "%.0f s" value

let missing (repository: JsonNode) (tool: Tool) =
    match toolResult repository tool.Key with
    | null -> "not measured"
    | result ->
        match result["failure"] with
        | null -> "not measured"
        | failure -> $"did not finish ({failure.GetValue<string>()})"

let formatBytes (bytes: float) =
    let megabytes = bytes / bytesPerMiB

    if megabytes >= 1000.0 then
        sprintf "%.1f GB" (bytes / bytesPerGiB)
    elif megabytes >= 10.0 then
        sprintf "%.0f MB" megabytes
    else
        sprintf "%.1f MB" megabytes

let escape (text: string) =
    text.Replace("&", "&amp;").Replace("<", "&lt;").Replace(">", "&gt;").Replace("\"", "&quot;")
