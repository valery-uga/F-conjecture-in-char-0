import Lean.Replay

/-!
Run with lean --run Audit.lean after building PrescribedRoot.
Check the logical dependencies of the actual proofs. In particular the
numerical argument must be independent of the scheme and cone inputs.
-/

open Lean

def dependencies (env : Lean.Kernel.Environment) (root : Name) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some c := env.find? n | throw <| IO.userError s!"Unknown constant {n}"
    if c.isUnsafe || c.isPartial then throw <| IO.userError s!"Uncheckable dependency {n}"
    if let .axiomInfo _ := c then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
    seen := seen.insert n
    if let .inductInfo i := c then todo := todo ++ i.all.toArray
    for m in c.getUsedConstantsAsSet do
      unless seen.contains m do todo := todo.push m
  return seen

def inspect (env : Lean.Kernel.Environment) (root : Name)
    (required forbidden : List Name) : IO Unit := do
  let seen ← dependencies env root
  IO.println s!"{root} uses {seen.size} declarations."
  for n in required ++ forbidden do
    unless (env.find? n).isSome do throw <| IO.userError s!"No declaration named {n}"
  for n in required do
    unless seen.contains n do throw <| IO.userError s!"Missing {n} in proof of {root}"
    IO.println s!"  includes {n}"
  for n in forbidden do
    if seen.contains n then throw <| IO.userError s!"Unexpected {n} in proof of {root}"
    IO.println s!"  excludes {n}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env := (← importModules #[{module := `PrescribedRoot}] {}).toKernelEnv
  let obstruction := `RationalSections.Localization.numerical_obstruction
  let separator := `RationalSections.LabelHeight.integral_separator
  let numerical := [obstruction, separator, `RationalSections.Localization.verified_cyclotomic,
    `RationalSections.Localization.verified_gap, `RationalSections.Compactness.invariant_measure,
    `RationalSections.Localization.word_recurrence, `RationalSections.Localization.direct_arithmetic]
  let geometry := [`ZeroMain.Space.StandardFacts, `ZeroMain.Space.Kapranov,
    `ZeroMain.Space.ExtendsLists, `ZeroMain.CurveClasses.FCone, `ZeroMain.Space.Realizes]
  let steps := [`ZeroMain.uniform_separation, `ZeroMain.Space.StandardFacts.separates,
    `ZeroMain.Space.Retain.on_family, `ZeroMain.degree_from_sections, `ZeroMain.active_iff,
    `ZeroMain.CurveClasses.Forget.on_F, `ZeroMain.CurveClasses.nonneg_of_mem,
    `ZeroMain.c_embedding, `ZeroMain.eq_of_cofinite, `ZeroMain.closed_of_retraction]
  inspect env `ZeroMain.theorem_1_1 (numerical ++ geometry ++ steps) []
  inspect env `ZeroMain.theorem_1_1_at_root
    [`ZeroMain.theorem_1_1, `ZeroMain.embedding_at_root, `ZeroMain.c_spec] []
  inspect env obstruction [`RationalSections.Localization.verified_cyclotomic] geometry
  inspect env `ZeroMain.Space.Retain.on_family [`ZeroMain.degree_from_sections] numerical
  inspect env `ZeroMain.CurveClasses.Forget.on_F [`ZeroMain.active_iff] numerical
  inspect env `ZeroMain.c_embedding [`ZeroMain.eq_of_cofinite] numerical
  IO.println "All dependency checks passed."
