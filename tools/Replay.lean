import Lean.Replay

/-! Verification executable only. Recheck all logical manuscript declarations
together over a clean Mathlib environment. No manuscript module is imported
into that starting kernel. This uses the same replay routine as leanchecker
without creating hundreds of parallel import environments. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let math ← importModules #[{module := `Mathlib}, {module := `Lean}] {} 0
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut duplicates := 0
  for arg in args do
    let m := arg.toName
    if math.allImportedModuleNames.contains m then
      throw (IO.userError s!"local import already loaded {arg}")
    let path ← findOLean m
    let mut files := #[path]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let f := level.adjustFileName path
      if ← f.pathExists then files := files.push f
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back? | throw (IO.userError s!"no module {arg}")
    if data.constNames.size != data.constants.size then
      throw (IO.userError s!"bad inventory {arg}")
    for n in data.constNames, ci in data.constants do
      if ci.isUnsafe then throw (IO.userError s!"unsafe declaration {n}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"local axiom {n}")
      if let some other := cs[n]? then
        unless ci.isTheorem && other.isTheorem && other.type == ci.type do
          throw (IO.userError s!"unexpected duplicate {n}")
        if other.value? true != ci.value? true then
          throw (IO.userError s!"conflicting theorem bodies {n}")
        duplicates := duplicates + 1
      cs := cs.insert n ci
  let checked ← math.toKernelEnv.replay cs
  let mut count := 0
  for (n, ci) in cs do
    unless ci.isPartial do
      unless (checked.find? n).isSome do throw (IO.userError s!"missed {n}")
      count := count + 1
  IO.println s!"REPLAY {args.length} modules {count} logical declarations {duplicates} duplicate theorems"
