import ArchOne
open RationalSections RationalSections.LabelHeight RationalSections.Compactness

/-! Sum over the six possible names of an active triple. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}


open Observe.Counts (error steps)
variable {J : Type} [Fintype J] {g : J → Posn Ground} {π : J → AllPlaces Ground}
    {k : Fin 3} {i : ℕ} (a : System T t x j g (Face.star k) π)

theorem change_cost (big : primeP ≤ t) (ht : 0 < τ) (one : τ ≤ 1) :
    36*Real.sqrt (Counts.loss t)/τ^2 ≤ charge t τ := by
  have p : 0 ≤ Counts.loss t := (pos big).le
  have q : Counts.loss t ≤ 1 := top big
  have e : Counts.loss t ≤ Real.sqrt (Counts.loss t) := by
    rw [Real.le_sqrt p p]
    exact pow_le_of_le_one p q (by decide)
  have f := Real.sqrt_le_sqrt e
  rw [charge,div_le_div_iff₀ (pow_pos ht 2) (pow_pos ht 3)]
  have high : 0 ≤ Real.sqrt (Counts.loss t) := Real.sqrt_nonneg _
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le one (by decide : 2 ≤ 3))
    (by positivity : 0 ≤ 36*Real.sqrt (Counts.loss t))).trans
      (mul_le_mul_of_nonneg_right (by linarith only [f,high]) (by positivity))

theorem observe (core : Core T) (big : primeP ≤ t) (le : E t ≤ x)
    (room : jump 24 (jump j x) ≤ actionDepth) (ht : 0 < τ) (one : τ ≤ 1)
    (l : J) (z : RatFunc Ground)
    (hz : z ∈ box (Face.star k) (π l) (jump j x) ((Pack.reach x:ℝ)⁻¹/2)) :
    mass T.wt (fun b => τ ≤ atCore T (a.f l) b ∧
      tricolor (T.colors b (g l X)) (T.colors b (g l 0)) (T.colors b (g l (endpoint (Face.star k)))) ∧
      T.colors b (g l (X+z)) ≠ T.colors b (g l X)) ≤ 6*charge t τ := by
  let bad := fun (q : Paint) (b : T.Active) => τ ≤ atCore T (a.f l) b ∧
    colorsAt q (Face.star k) (T.colors b ∘ g l) ∧ q.val (T.colors b (g l (X+z))) ≠ 1
  have bound (q) : mass T.wt (bad q) ≤ charge t τ :=
    (one_named a core big le room ht one l q z hz).trans (change_cost big ht one)
  refine (mass_mono T.wt_nn ?_).trans ((mass_exists_le T.wt T.wt_nn bad).trans
    ((Finset.sum_le_sum (fun q _ => bound q)).trans ?_))
  · rintro b ⟨hit,tri,no⟩
    obtain ⟨q,c1,c2,c3⟩ := Row.star_repaint _ _ _ tri
    exact ⟨q,hit,⟨c1,c2,c3⟩,fun e => no (q.val.injective (e.trans c1.symm))⟩
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold charge; positivity)
  exact_mod_cast Blocks.paint_card_le

#print axioms observe
end ConcreteF.Windows.Arch

