import PyLean.Generated

open Lean PyLean.Heft

def process (line : String) : Except String String := do
  let i : Input ← fromJson? (← Json.parse line)
  return (toJson (run i)).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match process line with
    | .ok s => output.putStrLn s; output.flush
    | .error e => throw (IO.userError e)
