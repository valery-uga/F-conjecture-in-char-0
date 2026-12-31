import FRPoleCount
import FRPoleShift

/-!
# Passing periods and the cardinality of the pole residues

No assumption on the distribution of the lifted poles is used here. For
each final coloring and endpoint one picks one representative for each
first residue attained by a passing pole. Pairwise differences of the
reciprocal multipliers are units, so the centered orthogonality bound applies.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

variable {R k J C B : Type*} [CommRing R] [Fintype R] [Field k] [Fintype J]

omit [Fintype R] in
theorem pole_inverse_unit {x y z : R} (hx : IsUnit (x-z))
    (hy : IsUnit (y-z)) (d : IsUnit (x-y)) :
    IsUnit (Ring.inverse (x-z) - Ring.inverse (y-z)) := by
  have id : Ring.inverse (x-z) - Ring.inverse (y-z) =
      Ring.inverse (x-z) * Ring.inverse (y-z) * (-(x-y)) := by
    linear_combination
      -(Ring.inverse (x-z)) * Ring.inverse_mul_cancel (y-z) hy +
      Ring.inverse (y-z) * Ring.inverse_mul_cancel (x-z) hx
  rw [id]
  exact (hx.ringInverse.mul hy.ringInverse).mul d.neg

namespace PoleData

/-- One event at each residue. C is the type of candidate poles, B the
first residue field. This definition does not require a chosen list of
representatives. -/
def residueSet [Fintype B] (res : C → B) (pass : C → Prop) : Finset B :=
  Finset.univ.filter (fun b => ∃ c, pass c ∧ res c = b)

theorem residueSet_mem [Fintype B] {res : C → B} {pass : C → Prop} {b : B} :
    b ∈ residueSet res pass ↔ ∃ c, pass c ∧ res c = b := by simp [residueSet]

theorem period_count [Fintype B] (P : PoleData R k J) (offset : k)
    (F : k → ℝ) (hF : ∀ s, 0 ≤ F s) (hF' : ∀ s, F s ≤ 1)
    (gap : 1/2 < P.mean offset F 1 - P.mean offset F 0)
    (c : C → R) (res : C → B) (pass : C → Prop) (z a : R)
    (hc : ∀ i, IsUnit (c i-z)) (diff : ∀ i j, res i ≠ res j → IsUnit (c i-c j))
    (K : R → Prop) (steps : ∀ i, pass i → ∀ y, K y → ∃ j,
      P.step j = Ring.inverse (c i-z) * (y-a) ∧ P.passes offset F j)
    {θ : ℝ} (hθ : 0 < θ) (dense : θ ≤ prob K) :
    ((residueSet res pass).card : ℝ) ≤ 1 / θ := by
  let S := residueSet res pass
  have rep : ∀ b : ↥S, ∃ i, pass i ∧ res i = b.val := fun b => residueSet_mem.mp b.property
  choose I hi he using rep
  let m : ↥S → R := fun b => Ring.inverse (c (I b)-z)
  have unit (b b' : ↥S) (h : b ≠ b') : IsUnit (m b - m b') :=
    pole_inverse_unit (hc _) (hc _) (diff _ _ (by
      rw [he,he]; exact fun e => h (Subtype.ext e)))
  have d (b : ↥S) (y : R) (hy : K y) (r : R) :
      |P.mean offset F (r + m b * (y-a)) - P.mean offset F r| ≤
        1 / (4 * (Fintype.card R : ℝ)) := by
    obtain ⟨j,e,p⟩ := steps (I b) (hi b) y hy
    rw [show m b * (y-a) = P.step j from e.symm]
    exact P.drift offset F hF hF' p r
  simpa only [Fintype.card_coe] using pole_count_le (P.mean offset F) gap m unit K a d hθ dense

/-- Passing a finite family of increments suffices. The condition
at a single endpoint is enough when its opposite color has positive
residue density, even if the endpoint is chosen after seeing a coloring. -/
theorem endpoint_count [Fintype B] {Y : Type*}
    (P : PoleData R k J) (offset : k) (F : k → ℝ)
    (hF : ∀ s, 0 ≤ F s) (hF' : ∀ s, F s ≤ 1)
    (gap : 1/2 < P.mean offset F 1 - P.mean offset F 0)
    (c : C → R) (res : C → B) (pass : C → Prop) (z a : R)
    (hc : ∀ i, IsUnit (c i-z)) (diff : ∀ i j, res i ≠ res j → IsUnit (c i-c j))
    (v : Y → R) (good : Y → Prop)
    (tested : ∀ i, pass i → ∀ y, good y → ∃ j,
      P.step j = Ring.inverse (c i-z) * (v y-a) ∧ P.passes offset F j)
    {θ : ℝ} (hθ : 0 < θ)
    (dense : θ ≤ prob (fun r => ∃ y, good y ∧ v y = r)) :
    ((residueSet res pass).card : ℝ) ≤ 1 / θ := by
  apply period_count P offset F hF hF' gap c res pass z a hc diff _ _ hθ dense
  rintro i pi _ ⟨y,hy,rfl⟩
  exact tested i pi y hy

end PoleData

#print axioms pole_inverse_unit
#print axioms PoleData.period_count
#print axioms PoleData.endpoint_count
end ConcreteF.Final
