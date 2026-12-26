module Csff.Benchmarks.Program

open BenchmarkDotNet.Running

[<EntryPoint>]
let main argv =
    if argv.Length > 0 && argv[0] = "--gate" then
        Gate.run argv[1..]
    else
        let corpus = System.Environment.GetEnvironmentVariable "CSFF_ASPNETCORE"

        let types =
            [|
                typeof<Stages>
                typeof<NestedLambdas>
                if not (System.String.IsNullOrEmpty corpus) then
                    typeof<Corpus>
            |]

        BenchmarkSwitcher.FromTypes(types).Run argv |> ignore
        0
