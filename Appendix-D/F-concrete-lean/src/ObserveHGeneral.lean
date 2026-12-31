import ObserveDisplacements

/-! The two horizontal experiments on their normalized charts. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe.Horizontal
set_option maxHeartbeats 850000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD


open RationalSections.Localization (placeNorm AllPlaces)
open ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ExplicitCurve (E)
variable {B m : ℕ} {v : AllPlaces Ground} {s : Ground} {star : Bool}

theorem diff_general (g : Grid (E B) m) (star : Bool) {i j : Fin m} (ne : i ≠ j) :
    General star star (lineDepth B)
      ((test star (g.value j)-X)-(test star (g.value i)-X)) := by
  rw [(geometry _ _).1,(geometry _ _).1]
  let t := g.value j - g.value i
  have nz : t ≠ 0 := sub_ne_zero.mpr (g.inj.ne ne.symm)
  have st : C t ∈ opSet omegaK (E (E B)+1) := by
    unfold t; rw [map_sub]
    exact opSet_sub (g.depth _) (g.depth _)
  have cap := opSet_mono _ (Nat.le_succ _) st
  have neg : C (-t) ∈ opSet omegaK (lineDepth B) := by rw [map_neg]; exact opSet_neg st
  have z : C (0:Ground) ∈ opSet omegaK (lineDepth B) := by rw [map_zero]; exact opSet_zero _ _
  cases star
  · refine ⟨t,-t,0,?_,⟨⟨cap,neg,z⟩,by simp,fun _ => nz,by simp⟩⟩
    simp only [Bool.false_eq_true,if_false,t,poly,map_neg,map_sub,map_zero]
    ring
  refine ⟨0,t,-t,?_,⟨⟨z,cap,neg⟩,fun _ => ⟨rfl,nz⟩,by simp,fun _ => ⟨nz,neg_ne_zero.mpr nz⟩⟩⟩
  simp only [if_true,t,poly,map_neg,map_sub,map_zero]
  ring

variable {N i M n H K : ℕ} {e a L : ℝ} {s : Schedule N}
    {T : Table Ground} {J : Type} [Fintype J] {D : J → Chart T}

theorem inside (p : Profiles D s i e) (b : Precision s i m n M e L)
    (j : J) {y : RatFunc Ground} (hy : y ∈ localBox (D j).linear (D j).v (s.B (i+1))) :
    y ∈ (D j).tests s i := by
  have le := (E.grows _).trans ((before _).trans ((s.narrow i p.lt).trans (s.base i)))
  have hi := (width_cost ((s.big i).trans (s.base i))).2.2.trans (s.later i p.lt)
  have l := b.depth
  unfold lineDepth at l
  exact box_mono (by omega : E (E (s.B (i+1)))+1 ≤ s.D (i+1)-1) le_rfl hy

#print axioms diff_general
end ConcreteF.Windows.Observe.Horizontal
