import MarksBounds

/-!
# Integer calculations in a cyclotomic field

An element is represented by a finite sum of integer multiples of powers
of a primitive (3p)-th root. To test for zero, multiply by (1-X^3)(1-X^p)
and reduce exponents modulo 3p. The extra factors remove exactly the
nonprimitive roots. This test requires no algebraic-number oracle.
-/
namespace ConcreteF.Exact
open scoped Polynomial
open Polynomial

abbrev Co := List (ℕ × ℤ)

def negCo (L : Co) : Co := L.map (fun t => (t.1, -t.2))
def shiftCo (n : ℕ) (L : Co) : Co := L.map (fun t => (n+t.1,t.2))
def subCo (L R : Co) : Co := L ++ negCo R
def factor (n : ℕ) (L : Co) : Co := subCo L (shiftCo n L)
def shadow (p : ℕ) (L : Co) : Co := factor 3 (factor p L)
def mulCo : Co → Co → Co
  | [], _ => []
  | (i,a)::L, R => R.map (fun t => (i + t.1, a * t.2)) ++ mulCo L R

def slot (n r : ℕ) : Co → ℤ
  | [] => 0
  | (i,a)::L => (if i % n = r then a else 0) + slot n r L

def zeroCo (p : ℕ) (L : Co) : Bool :=
  decide (∀ j : Fin (3*p), slot (3*p) j.val (shadow p L) = 0)

noncomputable section
variable {K : Type*} [Field K] {w : K}

def value (w : K) : Co → K
  | [] => 0
  | (i,a)::L => (a : K) * w^i + value w L

theorem value_append (w : K) (L R : Co) :
    value w (L ++ R) = value w L + value w R := by
  induction L with
  | nil => simp [value]
  | cons t L h => rcases t with ⟨i,a⟩; simp [value,h,add_assoc]

theorem value_sub (w : K) (L R : Co) :
    value w (subCo L R) = value w L - value w R := by
  have neg : value w (negCo R) = -value w R := by
    induction R with
    | nil => simp [negCo,value]
    | cons t R h =>
      rcases t with ⟨i,a⟩
      simp [negCo,value] at h ⊢
      rw [h]; ring
  rw [subCo,value_append,neg,sub_eq_add_neg]

theorem value_factor (w : K) (n : ℕ) (L : Co) :
    value w (factor n L) = (1-w^n)*value w L := by
  have sh : value w (shiftCo n L) = w^n * value w L := by
    induction L with
    | nil => simp [shiftCo,value]
    | cons t L h =>
      rcases t with ⟨i,a⟩
      simp [shiftCo,value] at h ⊢
      rw [h,pow_add]; ring
  rw [factor,value_sub,sh,sub_mul,one_mul]

theorem value_mul (w : K) (L R : Co) :
    value w (mulCo L R) = value w L * value w R := by
  induction L with
  | nil => simp [mulCo,value]
  | cons t L h =>
    rcases t with ⟨i,a⟩
    rw [mulCo,value_append,h,value,add_mul]
    congr 1
    clear h
    induction R with
    | nil => simp [value]
    | cons t R ih =>
      rcases t with ⟨j,b⟩
      simp only [List.map_cons,value,Int.cast_mul,pow_add]
      rw [ih]; ring

theorem slot_value {n : ℕ} (hn : 0 < n) (hw : w^n = 1) (L : Co) :
    ∑ j : Fin n, (slot n j.val L : K) * w^j.val = value w L := by
  induction L with
  | nil => simp [slot,value]
  | cons t L ih =>
    rcases t with ⟨i,a⟩
    simp only [value,slot,Int.cast_add,add_mul,Finset.sum_add_distrib]
    rw [ih]
    congr 1
    let j : Fin n := ⟨i % n,Nat.mod_lt _ hn⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [if_pos rfl]
      have e : w^i = w^(i % n) := by
        calc
          w^i = w^(i%n+n*(i/n)) := by rw [Nat.mod_add_div]
          _ = _ := by rw [pow_add,pow_mul,hw,one_pow,mul_one]
      rw [e]
    · intro k _ hk
      rw [if_neg (show i % n ≠ k.val from fun e => hk (Fin.ext e.symm))]
      simp

def toPoly (n : ℕ) (L : Co) : K[X] :=
  ∑ j : Fin n, Polynomial.C (slot n j.val L : K) * Polynomial.X^j.val

theorem toPoly_eval {n : ℕ} (hn : 0 < n) (hw : w^n = 1) (L : Co) :
    (toPoly n L).eval w = value w L := by
  rw [← slot_value hn hw]
  simp [toPoly,eval_finsetSum]

theorem toPoly_deg {n : ℕ} (hn : 0 < n) (L : Co) :
    (toPoly n L : K[X]).natDegree < n := by
  apply lt_of_le_of_lt _ (Nat.sub_lt hn (by decide : 0 < 1))
  refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  have := i.isLt
  omega

theorem toPoly_coeff {n : ℕ} (L : Co) (j : Fin n) :
    (toPoly n L : K[X]).coeff j.val = (slot n j.val L : K) := by
  rw [toPoly,finsetSum_coeff,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [coeff_C_mul_X_pow,if_pos rfl]
  · intro i _ h
    rw [coeff_C_mul_X_pow,if_neg (show j.val ≠ i.val from fun e => h (Fin.ext e.symm))]

variable [CharZero K] {p : ℕ}

def rationalForm : Co → ℚ[X]
  | [] => 0
  | (i,a)::L => Polynomial.C (a:ℚ) * Polynomial.X^i + rationalForm L

theorem rationalForm_eval (w : K) (L : Co) :
    aeval w (rationalForm L) = value w L := by
  induction L with
  | nil => simp [rationalForm,value]
  | cons t L ih =>
    rcases t with ⟨i,a⟩
    simp [rationalForm,value,ih]

theorem value_conjugate (hp : p.Prime) (hw : IsPrimitiveRoot w (3*p))
    {L : Co} (h : value w L = 0) {i : ℕ} (hi : i.Coprime (3*p)) :
    value (w^i) L = 0 := by
  have pos : 0 < 3*p := Nat.mul_pos (by decide) hp.pos
  have _ : NeZero ((3*p:ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr pos.ne'⟩
  have eq₁ := hw.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat pos)
  have eq₂ := (hw.pow_of_coprime i hi).minpoly_eq_cyclotomic_of_irreducible
    (cyclotomic.irreducible_rat pos)
  have dv := minpoly.dvd ℚ w ((rationalForm_eval w L).trans h)
  rw [← eq₁,eq₂] at dv
  obtain ⟨Q,hQ⟩ := dv
  rw [← rationalForm_eval (w^i) L,hQ,map_mul,minpoly.aeval,zero_mul]

theorem zeroCo_iff (hp : p.Prime) (hw : IsPrimitiveRoot w (3*p)) (L : Co) :
    zeroCo p L = true ↔ value w L = 0 := by
  have pos : 0 < 3*p := Nat.mul_pos (by decide) hp.pos
  rw [zeroCo,decide_eq_true_eq]
  constructor
  · intro h
    have eq := slot_value pos hw.pow_eq_one (shadow p L)
    simp only [h,Int.cast_zero,zero_mul,Finset.sum_const_zero] at eq
    have h₃ := (IsPrimitiveRoot.pow pos hw (show 3*p = 3*p from rfl)).ne_one hp.one_lt
    have hp' := (IsPrimitiveRoot.pow pos hw (Nat.mul_comm 3 p)).ne_one (by decide)
    rw [shadow,value_factor,value_factor] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left
      (sub_ne_zero.mpr (Ne.symm h₃)))).resolve_left (sub_ne_zero.mpr (Ne.symm hp'))
  · intro h
    let f := fun j : Fin (3*p) => w^j.val
    have inj : Function.Injective f := fun i j e => Fin.ext (hw.pow_inj i.isLt j.isLt e)
    have vanish : ∀ j, (toPoly (3*p) (shadow p L)).eval (f j) = 0 := by
      intro j
      have eq : (f j)^(3*p) = 1 := by
        unfold f
        rw [← pow_mul,Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]
      rw [toPoly_eval pos eq,shadow,value_factor,value_factor]
      by_cases h3 : 3 ∣ j.val
      · obtain ⟨n,hn⟩ := h3
        have hp' : (f j)^p = 1 := by
          unfold f
          rw [← pow_mul,hn,show 3*n*p = 3*p*n by ring,pow_mul,hw.pow_eq_one,one_pow]
        rw [hp',sub_self,zero_mul,mul_zero]
      by_cases hpp : p ∣ j.val
      · obtain ⟨n,hn⟩ := hpp
        have h₃ : (f j)^3 = 1 := by
          unfold f
          rw [← pow_mul,hn,show p*n*3 = 3*p*n by ring,pow_mul,hw.pow_eq_one,one_pow]
        rw [h₃,sub_self,zero_mul]
      have cop : j.val.Coprime (3*p) := Nat.coprime_mul_iff_right.mpr
        ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm,
         (hp.coprime_iff_not_dvd.mpr hpp).symm⟩
      rw [show value (f j) L = 0 from value_conjugate hp hw h cop,mul_zero,mul_zero]
    have z := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj vanish
      (by rw [Fintype.card_fin]; exact toPoly_deg pos _)
    intro j
    have he := toPoly_coeff (K := K) (shadow p L) j
    rw [z,coeff_zero] at he
    exact Int.cast_eq_zero.mp he.symm

#print axioms zeroCo_iff

end
end ConcreteF.Exact
