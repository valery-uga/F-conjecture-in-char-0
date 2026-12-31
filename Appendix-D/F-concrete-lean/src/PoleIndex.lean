import PoleCombine

/-! A finite list of candidate pole charts, independent of the final drift. -/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Physical ConcreteF.Motions
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (P E)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.PoleWork
set_option maxHeartbeats 1050000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x : ℕ}

abbrev Index (x : ℕ) := ↥(Signed.multipliers x) × Fin 3
def candidate (j : Index x) := choice j.1.val j.2

theorem populated (x : ℕ) : Nonempty (Index x) :=
  ⟨(⟨1,ObliqueFreq.mult_at.mpr (by rw [Units.val_one,map_one]; exact opSet_one _ _)⟩,0)⟩

theorem count_index (big : primeP ≤ x) : Fintype.card (Index x) ≤ jump 2 x := by
  let f := fun j : ↥(Signed.multipliers x) =>
    (⟨C j.val.val,ObliqueFreq.mult_at.mp j.property⟩ : ↥(opSet omegaK x))
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (Units.ext (RatFunc.C_injective (congrArg Subtype.val e)))
  have k := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe (opSet omegaK x)] at k
  have c := k.trans (CRT.Lattice.opSet_card_step_E _ big)
  have hi := (Regular.p100 big).trans (E.grows x)
  rw [Fintype.card_prod,Fintype.card_fin]
  refine (Nat.mul_le_mul c (by omega : 3 ≤ E x)).trans ?_
  rw [←sq]
  exact (Row.Sc.pow_le_P hi (by decide)).trans
    ((P_le_jump 0 _).trans (((jump 0).mono (E_le_jump 0 _)).trans (jump_comp (by decide) (by decide))))

theorem candidate_short (j : Index x) : (candidate j).Short (x+1) := by
  let u := j.1.val
  have s : C u.val ∈ opSet omegaK x := ObliqueFreq.mult_at.mp j.1.property
  have a : C (1+u.val) ∈ opSet omegaK (x+1) := by
    rw [map_add,map_one]; exact opSet_add (opSet_one _ _) s
  have b : C (-u.val) ∈ opSet omegaK (x+1) := by rw [map_neg]; exact opSet_neg s
  have i : C (u⁻¹).val ∈ opSet omegaK (x+1) := by
    rw [Units.val_inv_eq_inv_val,map_inv₀]; exact opSet_inv s
  have one : C (1:Ground) ∈ opSet omegaK (x+1) := by rw [map_one]; exact opSet_one _ _
  have z : C (0:Ground) ∈ opSet omegaK (x+1) := by rw [map_zero]; exact opSet_zero _ _
  have h := opSet_mono _ (Nat.le_succ _) s
  change (choice u j.2).Short _
  generalize j.2 = l
  fin_cases l
  · exact ⟨a,i,z,b⟩
  · exact ⟨one,i,h,b⟩
  exact ⟨h,one,one,b⟩

theorem hit (core : Core T) {i : T.Active} (hi : 0 < T.wt i)
    (ev : childAt T p i) (ret : Recur (T.colors i) x) (room : x+2 ≤ actionDepth) :
    ∃ j : Index x, LinearChild.triangle T (candidate j).chart p i := by
  obtain ⟨u,sm,left,right⟩ := ret
  have h : point u ∈ opSet omegaK (x+2) := by
    unfold point
    exact opSet_sub (opSet_add (opSet_one _ _) sm) (opSet_div sm (opSet_X _ _))
  obtain ⟨j,ord⟩ := trichotomy u (core.law.quartets T.wt_nn i hi)
    (opSet_mono _ (by omega) sm) (opSet_one _ _) (opSet_X _ _)
    (opSet_mono _ room h) ev.1 left right
  exact ⟨(⟨u,ObliqueFreq.mult_at.mpr sm⟩,j),ev.2,ord⟩

#print axioms hit
end ConcreteF.Windows.PoleWork
