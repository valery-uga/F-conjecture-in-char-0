import MarksOps

/-!
# Bounded integral power sums in the cyclotomic field

Coordinates of products can be estimated without calculating any
multiplication table. We use the two geometric sums for the third and
the p-th roots. For p congruent to 1 modulo 3, the term of exponent
2(p-1) occurs exactly once in the sum over powers of w^3, and all
higher terms are reduced by 1 + w^p + w^(2p) = 0.
-/

open scoped Classical
noncomputable section
namespace ConcreteF.Budget

variable {K : Type*} [Field K] {w x y : K} {D n m : ℕ}

/-- A linear combination of 1,w,...,w^(D-1) with integral coefficients
of absolute value at most n. -/
def Span (w : K) (D n : ℕ) (x : K) : Prop :=
  ∃ a : Fin D → ℤ, (∀ i, (a i).natAbs ≤ n) ∧ x = ∑ i, (a i : K) * w ^ i.val

theorem Span.mono (hx : Span w D n x) (h : n ≤ m) : Span w D m x := by
  obtain ⟨a,ha,r⟩ := hx
  exact ⟨a,fun i => (ha i).trans h,r⟩

theorem Span.zero : Span w D n 0 :=
  ⟨fun _ => 0,fun i => by simp,by simp⟩

theorem Span.pow {j : ℕ} (hj : j < D) : Span w D 1 (w ^ j) := by
  let k : Fin D := ⟨j,hj⟩
  refine ⟨fun i => if i = k then 1 else 0,?_,?_⟩
  · intro i
    by_cases h : i = k <;> simp [h]
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [k]
    · intro i _ hi
      simp [hi]

theorem Span.one (hD : 0 < D) : Span w D 1 1 := by
  simpa only [pow_zero] using Span.pow (w := w) hD

theorem Span.gen (hD : 1 < D) : Span w D 1 w := by
  simpa only [pow_one] using Span.pow (w := w) hD

theorem Span.neg (hx : Span w D n x) : Span w D n (-x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨fun i => -a i,fun i => by simpa using ha i,by simp [Finset.sum_neg_distrib]⟩

theorem Span.add (hx : Span w D n x) (hy : Span w D m y) : Span w D (n+m) (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  refine ⟨fun i => a i + b i,?_,by simp [add_mul,Finset.sum_add_distrib]⟩
  exact fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ha i) (hb i))

theorem Span.sub (hx : Span w D n x) (hy : Span w D m y) : Span w D (n+m) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Span.int_mul (hx : Span w D n x) {a : ℤ} (ha : a.natAbs ≤ m) :
    Span w D (m*n) ((a : K) * x) := by
  obtain ⟨b,hb,rfl⟩ := hx
  refine ⟨fun i => a * b i,?_,by simp [Finset.mul_sum,mul_assoc]⟩
  intro i
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul ha (hb i)

theorem Span.sum {I : Type*} (s : Finset I) (f : I → K)
    (hf : ∀ i ∈ s, Span w D n (f i)) : Span w D (s.card * n) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Span.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,add_mul,one_mul,Nat.add_comm]
    exact (hf _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

/-- The one power just outside the basis admits integral coefficients
bounded by D. This includes p = 2^1279 - 1. -/
theorem last_power {p : ℕ} (hp : 3 < p) (hmod : p % 3 = 1)
    (hw : IsPrimitiveRoot w (3*p)) :
    Span w (2*(p-1)) (2*(p-1)) (w^(2*(p-1))) := by
  let a := 2*(p/3)
  have ha : 3*a = 2*(p-1) := by unfold a; omega
  have ha' : a ∈ Finset.range p := Finset.mem_range.mpr (by unfold a; omega)
  have pos : 0 < 3*p := by omega
  have hpw : IsPrimitiveRoot (w^3) p := IsPrimitiveRoot.pow pos hw rfl
  have h3w : IsPrimitiveRoot (w^p) 3 := IsPrimitiveRoot.pow pos hw (Nat.mul_comm 3 p)
  have block : (w^p)^2 + w^p + 1 = 0 := by
    have h := h3w.geom_sum_eq_zero (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add] at h
    rw [← h]
    ring
  let s := (Finset.range p).erase a
  have rest : Span w (2*(p-1)) (s.card * 2) (∑ i ∈ s, (w^3)^i) := by
    apply Span.sum
    intro i hi
    rw [← pow_mul]
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    have hi' := Finset.mem_range.mp hi
    by_cases h : 3*i < 2*(p-1)
    · exact (Span.pow h).mono (by decide)
    have hi2 : 2*p ≤ 3*i := by omega
    have eq : w^(3*i) = -(w^(3*i-p)+w^(3*i-2*p)) := by
      have f : w^(3*i) + (w^(3*i-p)+w^(3*i-2*p)) = 0 := by
        calc
          _ = ((w^p)^2 + w^p + 1) * w^(3*i-2*p) := by
            rw [add_mul,add_mul,one_mul,← pow_mul,← pow_add,← pow_add,
              show p*2+(3*i-2*p) = 3*i by omega,
              show p+(3*i-2*p) = 3*i-p by omega,add_assoc]
          _ = 0 := by rw [block,zero_mul]
      exact eq_neg_of_add_eq_zero_left f
    rw [eq]
    exact ((Span.pow (show 3*i-p < 2*(p-1) by omega)).add
      (Span.pow (show 3*i-2*p < 2*(p-1) by omega))).neg
  have t : ∑ i ∈ s, (w^3)^i = -(w^(2*(p-1))) := by
    rw [show s = (Finset.range p).erase a from rfl,Finset.sum_erase_eq_sub ha',
      hpw.geom_sum_eq_zero (by omega), zero_sub,← pow_mul,ha]
  rw [t] at rest
  have cp : s.card * 2 = 2*(p-1) := by
    rw [show s = (Finset.range p).erase a from rfl,Finset.card_erase_of_mem ha',
      Finset.card_range,Nat.mul_comm]
  rw [cp] at rest
  simpa only [neg_neg] using rest.neg

/-- A reduction rule with all bounds made explicit. -/
structure Reduction (w : K) (D : ℕ) : Prop where
  large : 1 < D
  last : Span w D D (w^D)

theorem Reduction.le_pow (r : Reduction w D) {j : ℕ} (hj : j ≤ D) :
    Span w D D (w ^ j) := by
  rcases lt_or_eq_of_le hj with h|h
  · exact (Span.pow h).mono r.large.le
  · rw [h]
    exact r.last

theorem Span.mul_gen (hx : Span w D n x) (r : Reduction w D) :
    Span w D (n*(D*D)) (w*x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  rw [Finset.mul_sum]
  have e : n*(D*D) = (Finset.univ : Finset (Fin D)).card * (n*D) := by
    rw [Finset.card_univ, Fintype.card_fin]
    ring
  rw [e]
  apply Span.sum
  intro i _
  rw [mul_left_comm,← pow_succ']
  exact (r.le_pow i.isLt).int_mul (ha i)

theorem Span.mul_pow (hx : Span w D n x) (r : Reduction w D) (j : ℕ) :
    Span w D (n*(D*D)^j) (w^j*x) := by
  induction j with
  | zero => simpa only [pow_zero,one_mul,mul_one] using hx
  | succ j ih =>
    rw [pow_succ' w,pow_succ (D*D),← mul_assoc n,mul_assoc w]
    exact ih.mul_gen r

def multiplier (D : ℕ) := D*(D*D)^D

theorem Span.mul (hx : Span w D n x) (hy : Span w D m y) (r : Reduction w D) :
    Span w D (multiplier D * n * m) (x*y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  rw [Finset.sum_mul]
  have e : multiplier D * n * m =
      (Finset.univ : Finset (Fin D)).card * (n*(m*(D*D)^D)) := by
    rw [Finset.card_univ,Fintype.card_fin,multiplier]
    ring
  rw [e]
  apply Span.sum
  intro i _
  rw [mul_assoc]
  have hpos : 0 < D := Nat.zero_lt_of_lt r.large
  apply Span.int_mul _ (ha i)
  exact (hy.mul_pow r i.val).mono (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.mul_pos hpos hpos) i.isLt.le))

#print axioms last_power
#print axioms Span.mul

end ConcreteF.Budget
