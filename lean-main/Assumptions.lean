import PrescribedRoot
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
Audit every declaration of the new proof modules, including any helpers
outside the transitive closure of the main theorem. Also inspect the
definitions of the input records and their constructors for any dependence
on the height, decomposition, separator or numerical contradiction.
-/

open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let files := #[`DenseMaps, `ParameterLine, `CanonicalLine, `Infinity,
    `RestrictedPartition, `CurveClasses, `PullbackDegree, `ModuliFacts,
    `Families, `Separation, `MainTheorem, `PrescribedRoot]
  let mut count := 0
  for m in files do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[idx]!.constNames
    if ns.isEmpty then throwError "Empty module {m}"
    for n in ns do
      for ax in ← Lean.collectAxioms n do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
    count := count + ns.size
  logInfo m!"Checked {count} declarations from {files.size} modules. Permitted axioms {allowed}."

run_cmd do
  let env ← getEnv
  let inputs := #[`ZeroMain.Space.mk, `ZeroMain.CurveClasses.mk, `ZeroMain.CurveClasses.Forget.mk,
    `ZeroMain.Space.FourPoint.mk, `ZeroMain.Space.Kapranov.mk, `ZeroMain.Space.Retain.mk,
    `ZeroMain.Space.StandardFacts.mk, `ZeroMain.Space.ExtendsLists, `ZeroMain.Space.Realizes,
    `ZeroMain.CurveClasses.FCone]
  let banned := #[`RationalSections.LabelHeight.H, `RationalSections.LabelHeight.degreeOf,
    `RationalSections.LabelHeight.decomposed, `RationalSections.LabelHeight.Separates,
    `RationalSections.LabelHeight.integral_separator, `RationalSections.Localization.numerical_obstruction,
    `ZeroMain.theorem_1_1]
  for n in banned do
    unless env.contains n do throwError "Missing reference declaration {n}"
  let mut todo := inputs
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    if banned.contains n then throwError "Unexpected dependency {n} in geometric inputs"
    let some c := env.find? n | throwError "Unknown input dependency {n}"
    seen := seen.insert n
    for m in c.getUsedConstantsAsSet do
      unless seen.contains m do todo := todo.push m
  logInfo m!"Inspected {inputs.size} geometric inputs. Their {seen.size} dependencies exclude {banned}."
