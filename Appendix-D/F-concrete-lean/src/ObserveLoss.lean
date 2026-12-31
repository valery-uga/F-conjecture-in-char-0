import ObserveGoal
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Colors
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular
open ConcreteF.LinearChild (Menu number)
variable {T : Table Ground} {p r j i k : ℕ} {V : Type} [Fintype V]
    {π : V → PrimeOf Ground} {A : V → T.Active → Prop}
open ConcreteF.Windows.Observe ConcreteF.Windows.Observe.Horizontal

variable {time test : ℕ} {m : Menu p} {g : LinearChild.good m}

def Testable (v : PrimeOf Ground) (p time test : ℕ) (b : Pt Ground → Pt Ground) :=
  ∀ z ∈ points p, Bdd omegaK test (b z) ∧ closePt v time (b z) z

theorem trivial_test (v : PrimeOf Ground) (le : p ≤ test) :
    Testable v p time test id := by
  intro z hz
  exact ⟨((mem_points _).mp hz).mono le,by simp [closePt,(width_pos v time).le]⟩

theorem Covered.loss_bound (a : Covered T p time test π A m g)
    (core : Core T) (pt : p ≤ test) (b : V → Pt Ground → Pt Ground)
    (valid : ∀ j, Testable (π j) p time test (b j)) :
    ∑ j, mass T.wt (lost T (A j) m (b j)) ≤ loss (jump 10 p) := by
  let shift := fun k j => if a.v j = Sum.inr (π j) then
      sec (b j (mark m k)) - sec (mark m k) else 0
  have fit (k j) : shift k j ∈ box true (a.v j) (jump a.j0 a.x) ((Pack.reach a.x:ℝ)⁻¹/2) := by
    unfold shift
    split
    next eq =>
      rw [eq]
      obtain ⟨hx,hc⟩ := valid j _ (mark_mem m k)
      have hp := primeP_prime.pos.trans_le
        (a.big.trans (((E.grows _).trans a.le).trans ((jump 21).grows _)))
      exact box_mono a.later le_rfl (displacement hp a.reach
        (((mem_points _).mp (mark_mem m k)).mono pt) hx hc)
    exact zero_box (by positivity)
  have cost := a.pack.any core a.big a.le a.room a.pos a.one shift fit
  refine le_trans ?_ ((add_le_add le_rfl cost).trans a.bound)
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => (mass_mono T.wt_nn ?_).trans (mass_union_le T.wt_nn _ _)
  rintro u ⟨hu,ac,z,hz,ne⟩
  by_cases hit : a.pack.cover a.τ j u
  · obtain ⟨k,rfl⟩ := mark_of_vertex m hz
    refine Or.inr ⟨hit,ac.2,k,?_⟩
    change T.colors u (original (face m g) k + shift k j) ≠ T.colors u (original (face m g) k)
    rw [←mark_sec,show shift k j = _ from if_pos (a.same j u hu),add_sub_cancel]
    exact ne
  exact Or.inl ⟨hu,ac,hit⟩

#print axioms Covered.loss_bound
end ConcreteF.Windows.Colors
