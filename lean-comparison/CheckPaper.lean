import Lean.Replay

open Lean

/- Check the proof terms, not the list of imported files. A required name must
   occur in the transitive dependencies. A forbidden name must be absent. -/
def inspectProof (env : Lean.Kernel.Environment) (root : Name)
    (required forbidden : List Name) : IO Unit := do
  for n in root :: required ++ forbidden do
    unless (env.find? n).isSome do throw <| IO.userError s!"Unknown declaration {n}"
  let mut seen : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some c := env.find? n | throw <| IO.userError s!"Unknown dependency {n}"
    seen := seen.insert n
    if let .inductInfo i := c then todo := todo ++ i.all.toArray
    for m in c.getUsedConstantsAsSet do
      unless seen.contains m do todo := todo.push m
  IO.println s!"{root} uses {seen.size} declarations."
  for n in required do
    unless seen.contains n do throw <| IO.userError s!"Missing {n} in {root}"
    IO.println s!"  includes {n}"
  for n in forbidden do
    if seen.contains n then throw <| IO.userError s!"Unexpected {n} in {root}"
    IO.println s!"  excludes {n}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env := (← importModules #[{module := `PaperConclusion}] {}).toKernelEnv
  let r := fun s => ("RationalSections." ++ s).toName
  let l := fun s => ("RationalSections.Localization." ++ s).toName
  let newLocal := [l "PaperLocal.localisation",l "PaperLocal.mass", l "PaperLocal.expected_integrable"]
  let upper := [r "Blocks.paper_upper",r "Blocks.upper_arithmetic",r "Blocks.upper_mass"]
  let lower := [l "uniform_local_bound",l "direct_scalar",l "direct_arithmetic",
    l "non_singleton",l "grid_szemeredi",l "regular_all_degrees",l "supported_cover"]
  let rules := [r "Blocks.list_rules",r "Blocks.rules_at"]
  let old := [l "verified_cyclotomic",l "verified_no_universe",l "verified_gap",
    l "verified_local_lower",l "constants_gap",`ZeroPaper.no_F2,`ZeroPaper.no_F1_F2]
  let other := [l "PaperLocal.combined",l "PaperLocal.contradiction"]
  let given := [`ZeroPaper.givenMeasure,`ZeroPaper.generator_match,`ZeroPaper.correct_of_F2]
  inspectProof env (l "PaperLocal.localisation") (newLocal ++ lower ++ rules)
    (upper ++ old ++ other ++ given)
  inspectProof env (r "Blocks.paper_upper") (upper ++ rules)
    (newLocal ++ lower ++ old ++ other ++ given)
  inspectProof env `ZeroPaper.no_F1_F2_all_places
    (upper ++ lower ++ newLocal ++ rules ++ other ++ given)
    (old ++ [r "Compactness.invariant_measure",l "numerical_obstruction"])
  IO.println "All three all-place dependency checks passed."
