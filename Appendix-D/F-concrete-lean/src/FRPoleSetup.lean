import FRPoleEnd
import LocalHesseLift

/-!
# Construction of the period data for a given local quotient

The coefficient ring O maps to both k and R. Reductions of elements of k
are witnessed by fractions with denominator a unit in R. The inverse image
of 0 is an additive subgroup, hence every shift in the common law is small.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final.PoleData
variable {O k R A C : Type*} [CommRing O] [Field k] [CommRing R] [Nontrivial R]
    [CommRing A]

/-- The tuple consists of an endpoint, a candidate pole and a constant
represented as an affine ratio of three simultaneous lifts. -/
abbrev Arguments (C A : Type*) := Bool × C × A × A × A

omit [Nontrivial R] in
def carryKernel (L : QuotientLift O k R) : AddSubgroup k where
  carrier := {x : k | L.Reduces x 0}
  zero_mem' := L.reduces_zero
  add_mem' := by
    intro x y hx hy
    change L.Reduces x 0 at hx
    change L.Reduces y 0 at hy
    change L.Reduces (x+y) 0
    simpa only [zero_add] using hx.add hy
  neg_mem' := by
    intro x hx
    change L.Reduces x 0 at hx
    change L.Reduces (-x) 0
    simpa only [neg_zero] using hx.neg

def baseLift (L : QuotientLift O k R) (r : R) : k :=
  if r = 0 then 0 else if r = 1 then 1 else L.emb (L.lift r)

omit [Nontrivial R] in
theorem baseLift_reduces (L : QuotientLift O k R) (r : R) :
    L.Reduces (baseLift L r) r := by
  unfold baseLift
  split
  next e => rw [e]; exact L.reduces_zero
  split
  next e => rw [e]; exact L.reduces_one
  exact L.reduces_lift _

def increment (z : Bool) (c y : k) : k :=
  (y - (1 - endpoint k z)) / (c - endpoint k z)

def fromLifts (L : QuotientLift O k R) (π : A →+* R) (u : A → k)
    (d : C → k) (c : C → R) : PoleData R k (Arguments C A) where
  b := baseLift L
  b0 := by simp [baseLift]
  b1 := by simp [baseLift]
  inc j :=
    if IsUnit (π j.2.2.2.1 - π j.2.2.1) then
      increment j.1 (d j.2.1) (ratioAt u j.2.2)
    else 0
  step j :=
    if IsUnit (π j.2.2.2.1 - π j.2.2.1) then
      Ring.inverse (c j.2.1 - endpoint R j.1) *
        (residueRatio π j.2.2 - (1 - endpoint R j.1))
    else 0

variable {L : QuotientLift O k R} {π : A →+* R} {u : A → k}
    {d : C → k} {c : C → R}

omit [Nontrivial R] in
theorem endpoint_reduces (L : QuotientLift O k R) (z : Bool) :
    L.Reduces (endpoint k z) (endpoint R z) := by
  cases z
  · exact L.reduces_zero
  exact L.reduces_one

omit [Nontrivial R] in
theorem denom_unit (hc : ∀ i, IsUnit (c i) ∧ IsUnit (c i - 1)) (i : C) (z : Bool) :
    IsUnit (c i - endpoint R z) := by
  cases z
  · simpa [endpoint] using (hc i).1
  exact (hc i).2

theorem ratio_reduces (hu : ∀ a, L.Reduces (u a) (π a)) (y : A × A × A)
    (hy : IsUnit (π y.2.1 - π y.1)) :
    L.Reduces (ratioAt u y) (residueRatio π y) := by
  rw [residueRatio, quotientAt, mul_comm]
  exact ((hu y.2.2).sub (hu y.1)).div ((hu y.2.1).sub (hu y.1)) hy

theorem inc_reduces (hu : ∀ a, L.Reduces (u a) (π a))
    (hd : ∀ i, L.Reduces (d i) (c i)) (hc : ∀ i, IsUnit (c i) ∧ IsUnit (c i-1))
    (j : Arguments C A) :
    L.Reduces ((fromLifts L π u d c).inc j) ((fromLifts L π u d c).step j) := by
  rcases j with ⟨z,i,y⟩
  by_cases hy : IsUnit (π y.2.1 - π y.1)
  · simp only [fromLifts, if_pos hy]
    rw [mul_comm]
    exact ((ratio_reduces hu y hy).sub (L.reduces_one.sub (endpoint_reduces L z))).div
      ((hd i).sub (endpoint_reduces L z)) (denom_unit hc i z)
  simp only [fromLifts,if_neg hy]
  exact L.reduces_zero

theorem carry_reduces (hu : ∀ a, L.Reduces (u a) (π a))
    (hd : ∀ i, L.Reduces (d i) (c i)) (hc : ∀ i, IsUnit (c i) ∧ IsUnit (c i-1))
    (j : R × Arguments C A) :
    L.Reduces ((fromLifts L π u d c).carry j) 0 := by
  have h := ((baseLift_reduces L j.1).add (inc_reduces hu hd hc j.2)).sub
    (baseLift_reduces L (j.1 + (fromLifts L π u d c).step j.2))
  rw [sub_self] at h
  exact h

variable [Fintype R] [Fintype C] [Fintype A]

theorem shift_reduces (hu : ∀ a, L.Reduces (u a) (π a))
    (hd : ∀ i, L.Reduces (d i) (c i)) (hc : ∀ i, IsUnit (c i) ∧ IsUnit (c i-1))
    {ξ : k} (hξ : L.Reduces ξ 0) (a : Word R (Arguments C A)) :
    L.Reduces ((fromLifts L π u d c).shift ξ a) 0 :=
  (fromLifts L π u d c).shift_mem ξ (carryKernel L) hξ (carry_reduces hu hd hc) a

#print axioms fromLifts
#print axioms shift_reduces
end ConcreteF.Final.PoleData
