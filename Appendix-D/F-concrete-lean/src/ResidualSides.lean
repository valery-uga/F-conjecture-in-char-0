import ResidualCover
import CRTLatticeTree

/-!
# Finite good-side witnesses with a prescribed drift

For the normalized horizontal triangle and for triangles with three
distinct slopes, the only premises about the table are the finite
height tests and the size of its enlarged core. No scalar-law,
arithmetic, or selection premises remain. The loss parameter determines
the coverage threshold before the window and drift are chosen.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Tree
open ConcreteF.SecondChart (Good Bdd)
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4900
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {α η : ℝ} {A d u : ℕ} {T : Table Ground} {x y z : Pt Ground}

def driftRate (α η : ℝ) := min ((α^3/2^16)/1024) (η/4)

theorem drift_pos (ha : 0 < α) (he : 0 < η) : 0 < driftRate α η := by
  unfold driftRate
  positivity

theorem drift_small (ha : 0 < α) (ha1 : α ≤ 1) (η : ℝ) : driftRate α η ≤ 1 :=
  (min_le_left _ _).trans (by linarith only [pow_le_one₀ ha.le ha1 (n := 3)])

theorem Covered.weaken {I : Type} {K : Size} {e : ℕ}
    {W : T.Active → Prop} {m c : I → Ground} {t : ℝ}
    (h : Covered T K A e W m c α t) (le : t ≤ η) :
    Covered T K A e W m c α η := by
  obtain ⟨a,b,ab,inc,be,f,hit,norm⟩ := h
  refine ⟨a,b,ab,inc,be,f,hit,fun i => ?_⟩
  obtain ⟨fin,pos,bd,sz,supp,mv⟩ := norm i
  exact ⟨fin,pos,bd,sz,supp,fun w hw =>
    (mv w hw).trans (mul_le_mul_of_nonneg_left le (by norm_num))⟩

theorem horizontal_sides (K : Size)
    (big : primeP ≤ A) (base : scalarBound primeP ≤ A)
    (ha : 0 < α) (ha1 : α ≤ 1) (he : 0 < η)
    (tol : (driftRate α η)⁻¹ ≤ A)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 1 K A+3 ≤ d) :
    Covered T K A (H 1 K A) (baseEvent T) (pairM Ground) (pairC Ground) α (η/4) := by
  have pos := drift_pos ha he
  have rule := row_rule K (pairCoefficients base) big pos (drift_small ha ha1 η) tol le_rfl
  obtain ⟨p,hp⟩ := rule.tree
  exact (hp.pair_cover test expanded ha ha1 pos (min_le_left _ _) lim).weaken (min_le_right _ _)

theorem three_slope_sides (K : Size)
    (big : primeP ≤ A) (degree : primeP ≤ u+4)
    (base : scalarBound (u+4) ≤ A) (input : u ≤ A)
    (good : Good x y z) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (ha : 0 < α) (ha1 : α ≤ 1) (he : 0 < η)
    (tol : (driftRate α η)⁻¹ ≤ A)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 1 K A+8 ≤ d) :
    Covered T K A (H 1 K A) (rowEvent T x y z) (threeM x y z) (threeC x y z) α (η/4) := by
  have pos := drift_pos ha he
  obtain ⟨co⟩ := triangle_coeff hx hy hz degree base
  have rule := row_rule K co big pos (drift_small ha ha1 η) tol le_rfl
  obtain ⟨p,hp⟩ := rule.tree
  have le := input.trans ((H 1 K).grows A)
  exact (hp.three_cover good test expanded (hx.mono le) (hy.mono le) (hz.mono le)
    lim ha ha1 pos (min_le_left _ _)).weaken (min_le_right _ _)

#print axioms horizontal_sides
#print axioms three_slope_sides
end ConcreteF.TriEnergy.Residual.FixedField
