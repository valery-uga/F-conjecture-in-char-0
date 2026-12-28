import Lean4Lean.Replay

import Lean.Data.Json

open Lean

/-- Optional input inventory for the two-checker comparison. The
    wrapper keeps only aggregate digests of the sorted name sets
    and of the imported object files, excluding all absolute paths. -/
def inputInventory (env : Environment) (constants : Std.HashMap Name ConstantInfo) : IO Unit := do
  unless (← IO.getEnv "LEAN_AUDIT_INVENTORY") == some "1" do return
  for (name,_) in constants do
    IO.println ("ProofInput " ++ (toJson #["declaration",name.toString]).compress)
  for mod in env.header.moduleNames do
    let path ← findOLean mod
    IO.println ("ProofInput " ++ (toJson #["module",mod.toString,path.toString]).compress)

/- Uses unmodified Lean4Lean.Replay, compiled with the selected toolchain.
   Take exactly the logical dependency closure of the named theorems.
   Every entry must match the new environment, including proof terms. -/
def main (args : List String) : IO Unit := do
  let mods :: rest := args | throw <| IO.userError "List modules separated by commas, then theorems"
  if rest.isEmpty then throw <| IO.userError "List at least one theorem"
  initSearchPath (← findSysroot)
  let imports : Array Import := ((mods.splitOn ",").map fun m => {module := m.toName}).toArray
  let core := (← importModules #[{module := `Init.Core}] {}).toKernelEnv
  let loaded ← importModules imports {}
  let src := loaded.toKernelEnv
  let mut roots := #[]
  for r in rest do
    let some (.thmInfo _) := src.find? r.toName | throw <| IO.userError s!"Missing theorem {r}"
    roots := roots.push r.toName
    IO.println s!"Endpoint {r}"
  let mut todo := roots
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut axioms := #[]
  let mut thms := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if constants.contains n then continue
    let some c := src.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if c.isUnsafe || c.isPartial then throw <| IO.userError s!"Uncheckable dependency {n}"
    constants := constants.insert n c
    match c with
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      let some (.axiomInfo ax) := core.find? n
        | throw <| IO.userError s!"Axiom absent from Init.Core: {n}"
      unless ax.type == c.type && ax.levelParams == c.levelParams do
        throw <| IO.userError s!"Nonstandard axiom type for {n}"
      axioms := axioms.push n
    | .thmInfo _ => thms := thms + 1
    | .inductInfo i => todo := todo ++ i.all.toArray
    | .quotInfo _ => todo := todo.push `Eq
    | _ => pure ()
    for m in c.getUsedConstants do
      if !constants.contains m then todo := todo.push m
  inputInventory loaded constants
  IO.println s!"Transitive closure: {constants.size} declarations, including {thms} theorems."
  IO.println s!"Axioms: {axioms}"
  (← IO.getStdout).flush
  let ctx : Lean4Lean.Replay.Context := { newConstants := constants }
  let (added,kernel) ← Lean4Lean.Replay.replay ctx
    (.empty `CheckedProofs (stage₁ := false))
  IO.println s!"Lean4Lean made {added} successful addDecl calls."
  for (n,c) in constants do
    let some checked := kernel.find? n
      | throw <| IO.userError s!"Declaration missing after replay {n}"
    unless checked.type == c.type && checked.levelParams == c.levelParams &&
        checked.value? true == c.value? true do
      throw <| IO.userError s!"Declaration changed after replay {n}"
  IO.println s!"Lean4Lean replay passed for all {roots.size} endpoints and {constants.size} declarations."
