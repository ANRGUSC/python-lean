import PyLean.Selectors
import PyLean.Generated
import PyLean.Patched

open Lean PyLean.Heft

def process (args : List String) (line : String) : Except String String := do
  if args == ["selector"] then
    let r : Selector.Request ← fromJson? (← Json.parse line)
    return (toJson (Selector.choose r)).compress
  let i : Input ← fromJson? (← Json.parse line)
  return (toJson (if args == ["pr75"] then Patched.decideTask i else run i)).compress

def main (args : List String) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match process args line with
    | .ok s => output.putStrLn s; output.flush
    | .error e => throw (IO.userError e)
