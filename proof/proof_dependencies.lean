import Lean

/-! Offline build tool. List the constants reached from specified theorems,
including proof bodies, but stop at standard-library and external modules.
Usage: lean --run proof_dependencies.lean MODULES_FILE ROOTS_FILE OUTPUT_FILE
The module file contains one module name per line. The roots file contains
a list of "moduleName declarationName" pairs. No generated tool code enters
the platform submission. -/

open Lean

private def parseLines (s : String) : List String :=
  (s.splitOn "\n").map (fun line => line.trimAscii.toString) |>.filter (!·.isEmpty)

private def collect (constants : NameMap (Name × ConstantInfo)) (roots : Array Name) :
    Array String := Id.run do
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut result := #[]
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some (m,info) := constants.find? n | continue
    result := result.push s!"{m}\t{privateToUserName n}\t0\t0"
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  return result

def main (args : List String) : IO UInt32 := do
  let [moduleFile,rootFile,outFile] := args | throw (IO.userError "expected modules, roots, and output")
  initSearchPath (← findSysroot)
  let mods := (parseLines (← IO.FS.readFile moduleFile)).map String.toName
  let mut constants : NameMap (Name × ConstantInfo) := {}
  let mut regions := #[]
  for m in mods do
    let path ← findOLean m
    let (data,region) ← readModuleData path
    if data.isModule then throw (IO.userError s!"{m} uses split-module artifacts; load its private part")
    regions := regions.push region
    for n in data.constNames, info in data.constants do
      constants := constants.insert n (m,info)
  let mut roots := #[]
  for entry in parseLines (← IO.FS.readFile rootFile) do
    let [_m,n] := (entry.splitOn " ").filter (!·.isEmpty) | throw (IO.userError s!"bad root: {entry}")
    if !constants.contains n.toName then throw (IO.userError s!"missing root {n}")
    roots := roots.push n.toName
  let rows := collect constants roots
  IO.FS.writeFile outFile (String.intercalate "\n" rows.toList ++ "\n")
  IO.println s!"Reached {rows.size} declarations across {regions.size} local object files"
  return 0
