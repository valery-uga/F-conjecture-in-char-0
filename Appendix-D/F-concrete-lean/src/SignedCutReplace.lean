import SignedCutToggle
import VecClipDisjoint

/-!
# Returning from the auxiliary products to the requested multipliers

This is the end of Note F §6. A coordinate of the normalized pair of
row actions has the slightly larger constants 3t and 5u. The final
error on that coordinate is at most 8t.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Signed
open Spectral

variable {k G J S : Type*} [Field k] [CommGroup G] [Fintype J] [Fintype S]
    (T : Table k) (D : G →* Posn k)

omit [Fintype S] in
theorem product_drift {f : T.Point → ℝ} (hf : FiniteVec T f) (z : S → G)
    (U : Finset S) {r : ℝ} (h : ∀ v, rootNorm T (shift T (D (z v)) f - f) ≤ r) :
    rootNorm T (shift T (D (∏ v ∈ U, z v)) f - f) ≤ U.card * r := by
  induction U using Finset.induction_on with
  | empty => simp [rootNorm_zero,shift_one]
  | @insert i U hi ih =>
    rw [Finset.prod_insert hi,map_mul, Finset.card_insert_of_notMem hi, Nat.cast_succ]
    exact (shift_product_drift T hf _ _).trans
      ((add_le_add (h i) ih).trans_eq (by ring))

def auxiliary (x : G) (C : Cut S) (z : S → G) := x / maskProd z (complementCut C)

/-- Here z(v) is the lift of the target multiplier at place v alone. -/
theorem factor_drift {f : T.Point → ℝ} (hf : FiniteVec T f) (x : G)
    (C : Cut S) (z : S → G) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ v, C v = false → rootNorm T (shift T (D (z v)) f - f) ≤ r) :
    rootNorm T (shift T (D x) f - f) ≤
    rootNorm T (shift T (D (auxiliary x C z)) f - f) + Fintype.card S * r := by
  let p := maskProd z (complementCut C)
  have h' (v : S) : rootNorm T
      (shift T (D (if complementCut C v then z v else 1)) f - f) ≤ r := by
    cases e : C v
    · simpa [complementCut,e] using h v e
    simpa [complementCut,e,shift_one,rootNorm_zero] using hr
  have e : rootNorm T (shift T (D p) f - f) ≤ Fintype.card S * r := by
    simpa only [Finset.card_univ,p,maskProd] using product_drift T D hf _ Finset.univ h'
  have eq : D x = D (auxiliary x C z) * D p := by
    rw [← map_mul,auxiliary,div_mul_cancel]
  rw [eq]
  exact (shift_product_drift T hf _ _).trans (add_le_add le_rfl e)

def portError (S : Type*) [Fintype S] (t : ℝ) :=
  5*t / (100 * (Fintype.card S : ℝ)^2)

theorem port_budget [Nonempty S] (sz : Fintype.card J ≤ Fintype.card S) (t : ℝ) :
    (Fintype.card J : ℝ) * ((Fintype.card S : ℝ)*portError S t)^2 ≤ t^2 := by
  let m := (Fintype.card S : ℝ)
  have pos : 1 ≤ m := Nat.one_le_cast.mpr Fintype.card_pos
  have mp : 0 < m := by linarith
  have main : m * (m * portError S t)^2 ≤ t^2 := by
    change m * (m * (5*t/(100 * m^2)))^2 ≤ t^2
    field_simp
    linarith only [sq_nonneg t, mul_le_mul_of_nonneg_right pos (sq_nonneg t)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sz) (sq_nonneg _)).trans main

theorem toggle_replace [Nonempty S] (B : J → Op G) {b : T.Point → ℝ} (hb : FiniteVec T b)
    {t : ℝ} (ht : 0 ≤ t) (sz : Fintype.card J ≤ Fintype.card S)
    (C : J → Cut S) (x : J → G) (z : J → S → G)
    (controls : ∀ A : Cut J,
      rootNorm T (shift T (D (maskProd (fun j => auxiliary (x j) (C j) (z j)) A)) b - b) ≤ 3*t)
    (dom : ∀ f, FiniteVec T f → ∑ j, sqNorm T (applyOp T D (B j) f) ≤ sqNorm T f)
    (localTest : ∀ j v, C j v = false →
      rootNorm T (shift T (D (z j v)) (applyOp T D (B j) b) -
        applyOp T D (B j) b) ≤ portError S t) :
    ∑ j, sqNorm T (shift T (D (x j)) (applyOp T D (B j) b) - applyOp T D (B j) b)
      ≤ (8*t)^2 := by
  let y := fun j => auxiliary (x j) (C j) (z j)
  let v := fun j => applyOp T D (B j) b
  let r := (Fintype.card S : ℝ) * portError S t
  have br : 0 ≤ portError S t := by unfold portError; positivity
  have step (j : J) :
      sqNorm T (shift T (D (x j)) (v j) - v j) ≤
      (3/2) * sqNorm T (shift T (D (y j)) (v j) - v j) + 3*r^2 := by
    have h := factor_drift T D (apply_finite T D (B j) hb) (x j) (C j) (z j) br (localTest j)
    rw [← rootNorm_sq,← rootNorm_sq]
    let d := rootNorm T (shift T (D (y j)) (v j) - v j)
    change _ ≤ (3/2)*d^2 + 3*r^2
    refine (pow_le_pow_left₀ (rootNorm_nn _ _) h 2).trans ?_
    change (d + r)^2 ≤ _
    linarith only [sq_nonneg (d-2*r)]
  apply le_trans (Finset.sum_le_sum (fun j _ => step j))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have small : (Fintype.card J : ℝ) * r^2 ≤ t^2 := port_budget sz t
  have bound : ∑ j, sqNorm T (shift T (D (y j)) (v j) - v j) ≤ 4*(3*t)^2 :=
    toggle T D B hb y controls dom
  linarith only [small,bound,sq_nonneg t]

#print axioms toggle_replace
end ConcreteF.TriEnergy.Signed
