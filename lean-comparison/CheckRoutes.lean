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
  let env := (← importModules #[{module := `ZeroPaper}] {}).toKernelEnv
  let r := fun s => ("RationalSections." ++ s).toName
  let l := fun s => ("RationalSections.Localization." ++ s).toName
  let measure := [`ZeroPaper.correct_of_F2, `ZeroPaper.cleared_height,
    r "LabelHeight.height_primitive",r "Configuration.degree_from_bezout"]
  let compactness := [r "Compactness.invariant_measure",r "Compactness.eventual_obstruction",
    r "LabelHeight.reduction", l "numerical_obstruction", `ZeroPaper.decompose_of_F2]
  let recurrence := [l "word_recurrence",`DensityHalesJewett.densityHalesJewett,l "non_singleton"]
  let count := [l "verified_cyclotomic",l "verified_no_universe",l "verified_gap",
    l "constants_gap",l "verified_local_lower",r "Blocks.upper_mass"]
  let analysis := [l "direct_arithmetic",l "direct_scalar",l "horizontal_agreement",
    r "Tight.no_loss",r "Blocks.nine_limit",l "same_corner",l "regular_all_degrees"]
  let detail := [r "Blocks.four",l "side_and_line",l "exact_energy",l "construct_place",
    r "Labels.Changes.certain_class",r "Labels.Changes.linear_certain",
    r "Escape.complex_place_null",r "Residues.separation",r "Escape.repeats_period",
    r "Blocks.list_rules",r "Blocks.rules_at",l "supported_cover",l "uniform_local_bound"]
  let given := [`ZeroPaper.givenMeasure,`ZeroPaper.generator_match]
  inspectProof env `ZeroPaper.no_F1_F2
    (measure ++ given ++ count ++ recurrence ++ analysis ++ detail)
    (compactness ++ [`ZeroPaper.no_F2])
  inspectProof env `ZeroPaper.no_F2
    (measure ++ compactness ++ [r "LabelHeight.heights"] ++ count ++ recurrence ++ analysis)
    (given ++ [`ZeroPaper.no_F1_F2])
  inspectProof env `ZeroPaper.proposition_6_2
    (measure ++ given ++ recurrence ++ [r "LabelHeight.pencil_ae",r "LabelHeight.onPencil.finite_class"])
    (compactness ++ count)
  inspectProof env `ZeroPaper.local_results
    (measure ++ given ++ analysis ++ [l "verified_arguments",l "proposition_9_1",
      l "lemma_14_1",l "triangle_L1",l "odd_L1"])
    (compactness ++ count ++ recurrence)
  IO.println "All four dependency checks passed."
