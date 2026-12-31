import ExactHeightCoeff

/-!
# A division-free algorithm for the degree of a polynomial gcd

Coefficients are integer lists representing elements of Q(w). Every
step cancels the leading term of one polynomial after multiplication
by a nonzero constant. The sum of the degrees, counting the zero
polynomial as degree −1, gives the recursion budget.
-/
namespace ConcreteF.Exact

abbrev Vec := ℕ → Co

def rawSize (p m : ℕ) (A : Vec) : ℕ :=
  (Finset.range (m+1)).sup (fun j => if zeroCo p (A j) then 0 else j+1)

def cancel (a b : ℕ) (A B : Vec) : Vec := fun j =>
  subCo (mulCo (B b) (A j))
    (mulCo (A a) (if a-b ≤ j then B (j-(a-b)) else []))

def omitZeros : Co → Co
  | [] => []
  | (i,a)::L => if a = 0 then omitZeros L else (i,a)::omitZeros L

def compactCo (n : ℕ) (L : Co) : Co :=
  omitZeros (List.ofFn fun j : Fin n => (j.val,slot n j.val L))

/-- Store the finite vector explicitly and collect equal powers modulo 3p.
This keeps at most 3p terms per coefficient after a cancellation. -/
def compact (p m : ℕ) (A : Vec) : Vec :=
  let L := List.ofFn fun i : Fin (m+1) => compactCo (3*p) (A i.val)
  fun j => if h : j < L.length then L[j] else []

def gcdAux (p m : ℕ) : ℕ → Vec → Vec → Vec
  | 0, A, _ => A
  | fuel+1, A, B =>
    let a := rawSize p m A
    let b := rawSize p m B
    if a = 0 then B
    else if b = 0 then A
    else if b ≤ a then gcdAux p m fuel (compact p m (cancel (a-1) (b-1) A B)) B
    else gcdAux p m fuel (compact p m (cancel (b-1) (a-1) B A)) A

def gcd2 (p m : ℕ) (A B : Vec) : Vec := gcdAux p m (2*(m+1)) A B

def atSlot (L : List Co) : Vec := fun j => if h : j < L.length then L[j] else []

def store (m : ℕ) (A : Vec) : List Co := List.ofFn fun j : Fin (m+1) => A j.val

/-- The fold stores a list of coefficients at each step so the next
degree calculation does not repeatedly evaluate the whole tail. -/
def gcdStored (p m : ℕ) : List Vec → List Co
  | [] => []
  | A::L => store m (gcd2 p m A (atSlot (gcdStored p m L)))

def gcdAll (p m : ℕ) (L : List Vec) : Vec := atSlot (gcdStored p m L)

noncomputable section
open scoped Polynomial Classical
open Polynomial
variable {K : Type*} [Field K] {w : K} {m p : ℕ} {A B : Vec} {P Q : K[X]}

structure Represents (w : K) (m : ℕ) (A : Vec) (P : K[X]) : Prop where
  degree : P.natDegree ≤ m
  coeff : ∀ i, value w (A i) = P.coeff i

theorem omitZeros_value (w : K) (L : Co) : value w (omitZeros L) = value w L := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rcases t with ⟨i,a⟩
    by_cases h : a = 0 <;> simp [omitZeros,h,value,ih]

theorem compactCo_value {n : ℕ} (hn : 0 < n) (hw : w^n = 1) (L : Co) :
    value w (compactCo n L) = value w L := by
  have ofFn {m : ℕ} (f : Fin m → ℕ × ℤ) :
      value w (List.ofFn f) = ∑ i, ((f i).2 : K) * w^(f i).1 := by
    induction m with
    | zero => simp [value]
    | succ m ih =>
      rw [List.ofFn_succ,Fin.sum_univ_succ]
      cases eq : f 0 with
      | mk a b => rw [value,ih]
  rw [compactCo,omitZeros_value,ofFn]
  exact slot_value hn hw L

theorem Represents.compact (h : Represents w m A P)
    (hp : p.Prime) (hw : IsPrimitiveRoot w (3*p)) :
    Represents w m (Exact.compact p m A) P := by
  refine ⟨h.degree,fun j => ?_⟩
  by_cases hj : j < m+1
  · simp only [Exact.compact,List.length_ofFn,hj,dif_pos,List.getElem_ofFn]
    rw [compactCo_value (Nat.mul_pos (by decide) hp.pos) hw.pow_eq_one,h.coeff]
  · have hh := h.degree
    simp only [Exact.compact,List.length_ofFn,dif_neg hj,value,
      coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega)]

theorem Represents.store (h : Represents w m A P) :
    Represents w m (atSlot (Exact.store m A)) P := by
  refine ⟨h.degree,fun j => ?_⟩
  by_cases hj : j < m+1
  · simp only [Exact.store,atSlot,List.length_ofFn,hj,dif_pos,List.getElem_ofFn,h.coeff]
  · have hh := h.degree
    have ne : ¬j < (Exact.store m A).length := by simpa [Exact.store] using hj
    rw [atSlot,dif_neg ne,value,
      coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega)]

def sizeP (P : K[X]) := if P = 0 then 0 else P.natDegree+1

theorem sizeP_le (h : Represents w m A P) : sizeP P ≤ m+1 := by
  unfold sizeP
  split
  · exact Nat.zero_le _
  · exact Nat.succ_le_succ h.degree

theorem Represents.size [CharZero K] (h : Represents w m A P)
    (hp : p.Prime) (hw : IsPrimitiveRoot w (3*p)) :
    rawSize p m A = sizeP P := by
  unfold rawSize
  have he (i : ℕ) : zeroCo p (A i) = true ↔ P.coeff i = 0 := by
    rw [zeroCo_iff hp hw,h.coeff]
  by_cases hz : P = 0
  · subst P
    simp only [coeff_zero] at he
    have h₀ (i : ℕ) := (he i).mpr trivial
    simp [sizeP,h₀]
  rw [sizeP,if_neg hz]
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro i _
    split
    · exact Nat.zero_le _
    · rename_i ne
      exact Nat.succ_le_succ (le_natDegree_of_ne_zero (mt (he i).mpr ne))
  · have hi := Finset.mem_range.mpr (Nat.lt_succ_of_le h.degree)
    have hl := Finset.le_sup (f := fun i => if zeroCo p (A i) then 0 else i+1) hi
    have ne : ¬zeroCo p (A P.natDegree) = true := by
      rw [he,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hz
    simpa only [if_neg ne] using hl

def remPoly (P Q : K[X]) : K[X] :=
  Polynomial.C (Q.coeff Q.natDegree) * P -
    Polynomial.C (P.coeff P.natDegree) * (Q * Polynomial.X^(P.natDegree-Q.natDegree))

theorem rem_deg (P Q : K[X]) (hle : Q.natDegree ≤ P.natDegree) :
    (remPoly P Q).natDegree ≤ P.natDegree := by
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  omega

theorem rem_drop (hP : P ≠ 0) (hle : Q.natDegree ≤ P.natDegree) :
    sizeP (remPoly P Q) < sizeP P := by
  unfold sizeP
  rw [if_neg hP]
  split
  · omega
  · rename_i ne
    have f : (remPoly P Q).coeff P.natDegree = 0 := by
      rw [remPoly,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',
        if_pos (Nat.sub_le _ _),show P.natDegree-(P.natDegree-Q.natDegree) = Q.natDegree by omega,
        mul_comm,sub_self]
    have lt : (remPoly P Q).natDegree ≠ P.natDegree := by
      intro e
      rw [← e, coeff_natDegree] at f
      exact leadingCoeff_ne_zero.mpr ne f
    exact Nat.succ_lt_succ (lt_of_le_of_ne (rem_deg P Q hle) lt)

theorem Represents.cancel (hA : Represents w m A P) (hB : Represents w m B Q)
    (hle : Q.natDegree ≤ P.natDegree) :
    Represents w m (Exact.cancel P.natDegree Q.natDegree A B) (remPoly P Q) := by
  refine ⟨(rem_deg P Q hle).trans hA.degree,fun j => ?_⟩
  rw [Exact.cancel,remPoly,value_sub,value_mul,value_mul,coeff_sub,coeff_C_mul,
    coeff_C_mul,coeff_mul_X_pow',hA.coeff,hB.coeff,hA.coeff]
  split
  · rw [hB.coeff]
  · rfl

theorem rem_common (hQ : Q ≠ 0) (U : K[X]) :
    (U ∣ remPoly P Q ∧ U ∣ Q) ↔ (U ∣ P ∧ U ∣ Q) := by
  have unit : IsUnit (Polynomial.C (Q.coeff Q.natDegree)) := by
    rw [isUnit_C,coeff_natDegree,isUnit_iff_ne_zero]
    exact leadingCoeff_ne_zero.mpr hQ
  have aux (hd : U ∣ Q) :
      U ∣ Polynomial.C (P.coeff P.natDegree) * (Q * Polynomial.X^(P.natDegree-Q.natDegree)) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨unit.dvd_mul_left.mp ?_,h'⟩
    unfold remPoly at h
    simpa using dvd_add h (aux h')
  · rintro ⟨h,h'⟩
    exact ⟨dvd_sub (unit.dvd_mul_left.mpr h) (aux h'),h'⟩

variable [CharZero K]

theorem gcdAux_spec (hp : p.Prime) (hw : IsPrimitiveRoot w (3*p))
    (hA : Represents w m A P) (hB : Represents w m B Q) {fuel : ℕ}
    (budget : sizeP P + sizeP Q ≤ fuel) :
    ∃ R : K[X], Represents w m (gcdAux p m fuel A B) R ∧
      ∀ U : K[X], U ∣ R ↔ U ∣ P ∧ U ∣ Q := by
  induction fuel generalizing A B P Q with
  | zero =>
    have q : Q = 0 := by
      by_contra hq
      simp only [sizeP,if_neg hq] at budget
      omega
    subst Q
    exact ⟨P,hA,fun U => by simp⟩
  | succ fuel ih =>
    simp only [gcdAux,hA.size hp hw,hB.size hp hw]
    by_cases hzP : P = 0
    · subst P
      simp only [sizeP,if_true]
      exact ⟨Q,hB,fun U => by simp⟩
    by_cases hzQ : Q = 0
    · subst Q
      simp only [sizeP,if_neg hzP,if_true,Nat.succ_ne_zero]
      exact ⟨P,hA,fun U => by simp⟩
    have sp : sizeP P = P.natDegree+1 := if_neg hzP
    have sq : sizeP Q = Q.natDegree+1 := if_neg hzQ
    simp only [sp,sq,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,Nat.succ_le_succ_iff]
    by_cases hle : Q.natDegree ≤ P.natDegree
    · rw [if_pos hle]
      have drop := rem_drop hzP hle
      obtain ⟨R,r,e⟩ := ih ((hA.cancel hB hle).compact hp hw) hB (by omega)
      exact ⟨R,r,fun U => (e U).trans (rem_common hzQ U)⟩
    · rw [if_neg hle]
      have hle' := (not_le.mp hle).le
      have drop := rem_drop hzQ hle'
      obtain ⟨R,r,e⟩ := ih ((hB.cancel hA hle').compact hp hw) hA (by omega)
      exact ⟨R,r,fun U => (e U).trans ((rem_common hzP U).trans and_comm)⟩

theorem gcd2_spec (hp : p.Prime) (hw : IsPrimitiveRoot w (3*p))
    (hA : Represents w m A P) (hB : Represents w m B Q) :
    ∃ R : K[X], Represents w m (gcd2 p m A B) R ∧
      ∀ U : K[X], U ∣ R ↔ U ∣ P ∧ U ∣ Q :=
  gcdAux_spec hp hw hA hB (by
    have := sizeP_le hA
    have := sizeP_le hB
    omega)

theorem gcdAll_spec {I : Type*} (hp : p.Prime) (hw : IsPrimitiveRoot w (3*p))
    (L : List I) (A : I → Vec) (P : I → K[X]) (ok : ∀ i, Represents w m (A i) (P i)) :
    ∃ R : K[X], Represents w m (gcdAll p m (L.map A)) R ∧
      ∀ U : K[X], U ∣ R ↔ ∀ i ∈ L, U ∣ P i := by
  induction L with
  | nil =>
    refine ⟨0,⟨by simp,fun j => by simp [value,gcdAll,atSlot,gcdStored]⟩,?_⟩
    simp
  | cons i L ih =>
    obtain ⟨Q,hQ,eq⟩ := ih
    obtain ⟨R,hR,e⟩ := gcd2_spec hp hw (ok i) hQ
    refine ⟨R,hR.store,fun U => ?_⟩
    rw [e,eq]
    simp

#print axioms gcdAux_spec
#print axioms gcdAll_spec

end
end ConcreteF.Exact
