import ObserveRepaint

/-! A bounded witness for the full quadratic group supplies both its
quadratic chart and the linear restriction used in the starred case. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Counts

variable {T : Table Ground} {J : Type} [Fintype J] {t x j0 : ℕ}
open RatFunc (X C)
open ConcreteF.SecondChart
open Horizontal
variable {v : J → AllPlaces Ground} {d : J → Face}
open ConcreteF.Row (core_subset_expand)
open TriEnergy.Signed (atCore)
open RationalSections RationalSections.LabelHeight RationalSections.Compactness

def charge (t : ℕ) (τ : ℝ) := 132*Real.sqrt (Real.sqrt (loss t))/τ^3

namespace Pack
variable (a : Pack T t x j0 d v) {τ : ℝ}

def fail (a : Pack T t x j0 d v) (τ : ℝ) (u : Fin 3 → J → RatFunc Ground) (j : J) (b : T.Active) :=
  a.cover τ j b ∧ Ordered (T.colors b) (d j).x (d j).y (d j).z ∧
    ∃ k, T.colors b (original (d j) k + u k j) ≠ T.colors b (original (d j) k)

theorem any (core : Core T) (big : primeP ≤ t) (le : E t ≤ x)
    (room : jump 24 (jump j0 x) ≤ actionDepth) (ht : 0 < τ) (one : τ ≤ 1)
    (u : Fin 3 → J → RatFunc Ground)
    (hu : ∀ k j, u k j ∈ box true (v j) (jump j0 x) ((reach x:ℝ)⁻¹/2)) :
    ∑ j, mass T.wt (a.fail τ u j) ≤ 18*charge t τ := by
  let event := fun (j : J) (p : Paint × Fin 3) (b : T.Active) =>
    (a.recolor p.1).hit τ j b ∧
      p.1.val (T.colors b (original (d j) p.2 + u p.2 j)) ≠ p.2.succ
  have point (j) : mass T.wt (a.fail τ u j) ≤ ∑ p, mass T.wt (event j p) := by
    refine (mass_mono T.wt_nn ?_).trans (mass_exists_le T.wt T.wt_nn (event j))
    rintro b ⟨hit,ord,k,ne⟩
    obtain ⟨p,h⟩ := Face.colored _ ord
    have read : p.val (T.colors b (original (d j) k)) = k.succ := by
      fin_cases k
      · exact h.1
      · exact h.2.1
      exact h.2.2.1
    exact ⟨(p,k),⟨h,hit⟩,fun eq => ne (p.val.injective (eq.trans read.symm))⟩
  refine (Finset.sum_le_sum (fun j _ => point j)).trans ?_
  rw [Finset.sum_comm]
  have cost (p : Paint × Fin 3) : ∑ j, mass T.wt (event j p) ≤ charge t τ :=
    (a.recolor p.1).finish (painted_core core _) big le room ht one p.2 (u p.2) (hu p.2)
  refine (Finset.sum_le_sum (fun p _ => cost p)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold charge; positivity)
  have small := Blocks.paint_card_le
  exact_mod_cast (show Fintype.card Paint * 3 ≤ 18 by omega)

#print axioms any
end Pack
end ConcreteF.Windows.Observe
