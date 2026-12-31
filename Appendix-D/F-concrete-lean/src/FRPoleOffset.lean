import FRPoleSetup

/-!
# Choice of a common offset for every pole, lift and digit word

The two comparisons with the same auxiliary point require four exclusions,
one redundant. Each of the three remaining forbidden equations rules out
at most one offset. An interval of consecutive multiples of a small nonzero
element therefore supplies a single suitable choice.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final.PoleData

variable {k L : Type*} [Field k] [CharZero k]

theorem avoid_finite [Fintype L] (exclude : L → k) {a : k} (ha : a ≠ 0) :
    ∃ n : ℕ, n ≤ Fintype.card L ∧ ∀ i : L, n • a ≠ exclude i := by
  by_contra! bad
  have x (i : Fin (Fintype.card L + 1)) := bad i.val (Nat.le_of_lt_succ i.isLt)
  choose f h using x
  have inj : Function.Injective f := by
    intro i j e
    have eq := (h i).trans ((congrArg exclude e).trans (h j).symm)
    rw [nsmul_eq_mul,nsmul_eq_mul] at eq
    exact Fin.ext (Nat.cast_injective (R := k) (mul_right_cancel₀ ha eq))
  have b := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at b
  omega

variable {R A C : Type*} [CommRing R] [CommRing A]
    [Fintype R] [Fintype A] [Fintype C]

def regularBeta (c z y b : k) : Prop :=
  let β := (c-z)*b
  β ≠ 0 ∧ β ≠ (1-z)-z ∧ β+y-(1-z) ≠ 0 ∧ β+y-(1-z) ≠ y-z

def regularOffset (P : PoleData R k (Arguments C A)) (u : A → k) (d : C → k)
    (ξ : k) : Prop :=
  ∀ (z : Bool) (i : C) (y : A × A × A) (r : R) (a : Word R (Arguments C A)),
    regularBeta (d i) (endpoint k z) (ratioAt u y) (P.b r + P.shift ξ a)

abbrev Codes (R A C : Type*) [Fintype R] :=
  Arguments C A × R × Word R (Arguments C A) × Fin 3

private def forbidden (c z y base : k) (t : Fin 3) :=
  (if t = 0 then (0 : k) else if t = 1 then (1-z)-z else (1-z)-y) / (c-z) - base

omit [CharZero k] in
private theorem regular_of_avoids {c z y base ξ : k} (hd : c-z ≠ 0)
    (avoids : ∀ t, ξ ≠ forbidden c z y base t) : regularBeta c z y (base + ξ) := by
  have ne (v : k) (hv : ξ ≠ v/(c-z) - base) : (c-z)*(base+ξ) ≠ v := by
    intro eq
    apply hv
    rw [← eq, mul_div_cancel_left₀ _ hd, add_sub_cancel_left]
  have n0 := ne 0 (by simpa [forbidden] using avoids 0)
  have n1 := ne ((1-z)-z) (by simpa [forbidden] using avoids 1)
  have n2 := ne ((1-z)-y) (by simpa [forbidden] using avoids 2)
  exact ⟨n0,n1,fun e => n2 (by linear_combination e),fun e => n1 (by linear_combination e)⟩

omit [CommRing A] in
theorem offset_exists (P : PoleData R k (Arguments C A)) (u : A → k) (d : C → k)
    (ne : ∀ i z, d i - endpoint k z ≠ 0) {small : k} (nonzero : small ≠ 0) :
    ∃ n : ℕ, n ≤ Fintype.card (Codes R A C) ∧ P.regularOffset u d (n • small) := by
  let exclude : Codes R A C → k := fun code =>
    forbidden (d code.1.2.1) (endpoint k code.1.1) (ratioAt u code.1.2.2)
      (P.b code.2.1 + P.shift 0 code.2.2.1) code.2.2.2
  obtain ⟨n,bound,nf⟩ := avoid_finite exclude nonzero
  refine ⟨n,bound,?_⟩
  intro z i y r a
  have e : P.b r + P.shift (n • small) a = (P.b r + P.shift 0 a) + n • small := by
    unfold shift digitShift
    abel
  rw [e]
  exact regular_of_avoids (ne i z) (fun t => nf ((z,i,y),r,a,t))

omit [CommRing R] [CommRing A] in
theorem codes_card :
    Fintype.card (Codes R A C) =
      (2 * (Fintype.card C * (Fintype.card A * (Fintype.card A * Fintype.card A)))) *
      (Fintype.card R * ((4 * Fintype.card R)^
        (Fintype.card R * (2 * (Fintype.card C *
           (Fintype.card A * (Fintype.card A * Fintype.card A))))) * 3)) := by
  simp only [Codes,Arguments,Word,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fun,Fintype.card_fin]

variable {O : Type*} [CommRing O] [Nontrivial R] {E : QuotientLift O k R}
    {π : A →+* R} {u : A → k} {d : C → k} {c : C → R}

theorem pick_offset (hd : ∀ i, E.Reduces (d i) (c i))
    (hc : ∀ i, IsUnit (c i) ∧ IsUnit (c i-1)) (π : A →+* R) (u : A → k)
    {small : k} (nonzero : small ≠ 0) (zero : E.Reduces small 0) :
    ∃ n : ℕ, n ≤ Fintype.card (Codes R A C) ∧ E.Reduces (n • small) 0 ∧
      (fromLifts E π u d c).regularOffset u d (n • small) := by
  have ne (i : C) (z : Bool) : d i - endpoint k z ≠ 0 :=
    ((hd i).sub (endpoint_reduces E z)).ne_zero (denom_unit hc i z).ne_zero
  obtain ⟨n,b,h⟩ := offset_exists (fromLifts E π u d c) u d ne nonzero
  exact ⟨n,b,(carryKernel E).nsmul_mem (show small ∈ carryKernel E from zero) n,h⟩

#print axioms avoid_finite
#print axioms regularOffset
#print axioms offset_exists
#print axioms pick_offset
end ConcreteF.Final.PoleData
