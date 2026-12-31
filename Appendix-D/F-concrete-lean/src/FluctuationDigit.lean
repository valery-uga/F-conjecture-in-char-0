import FluctuationShift

/-!
# A finite product law for all the shift requests

One independent uniform digit is allocated to each required translation.
The average changes by at most one endpoint divided by the digit length.
The same finite digit set works at every chart and row.
-/
open scoped BigOperators Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.FourShifts
open Finset Function
noncomputable section
namespace ConcreteF.Fluct

variable {A I J K B : Type*} [Field K] [Fintype A]
  [Fintype I] [Fintype J] {N : ℕ}

def uni (A : Type*) [Fintype A] (_ : A) : ℝ := (Fintype.card A : ℝ)⁻¹

theorem uni_law (A : Type*) [Fintype A] [Nonempty A] : IsLaw (uni A) where
  nn x := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    rw [show (∑ x : A, uni A x) = ∑ _ : A, (Fintype.card A : ℝ)⁻¹ by rfl,
      sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀]
    exact Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)

theorem uni_wgt (f : A → ℝ) : wgt (uni A) f = 𝔼 a, f a := by
  rw [wgt,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  exact (Finset.mul_sum _ _ _).symm

private theorem digit_update [DecidableEq J] {D : Type*} [Fintype D] [Nonempty D] (j : J) (f : (J → D) → ℝ) :
    (𝔼 s, f s) = 𝔼 s, 𝔼 a : D, f (update s j a) := by
  let t (x : (J → D) × D) : (J → D) × D := (update x.1 j x.2,x.1 j)
  have ht : Involutive t := by
    rintro ⟨s,a⟩
    simp [t]
  let e : Equiv.Perm ((J → D) × D) := ⟨t,t,ht,ht⟩
  have h := Fintype.expect_equiv e (fun z => f (update z.1 j z.2)) (fun z => f z.1)
    (fun _ => rfl)
  rw [expect_prod,expect_prod] at h
  simpa only [Fintype.expect_const] using h.symm

private theorem run_avg (hN : 0 < N) (f : ℕ → ℝ) (h : ∀ x, f x ∈ Set.Icc 0 1) :
    |(𝔼 d : Fin N, f (d.val+1)) - (𝔼 d : Fin N, f d.val)| ≤ (N:ℝ)⁻¹ := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    Fintype.card_fin,← sub_div,Fin.sum_univ_eq_sum_range (fun x => f (x+1)),
    Fin.sum_univ_eq_sum_range f]
  have e : (∑ i ∈ range N, f (i+1)) - (∑ i ∈ range N, f i) = f N - f 0 := by
    have y := (sum_range_succ' f N).symm.trans (sum_range_succ f N)
    linarith
  rw [e, abs_div,abs_of_pos (show 0 < (N:ℝ) from Nat.cast_pos.mpr hN),← one_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by
    constructor <;> linarith [(h 0).1,(h 0).2,(h N).1,(h N).2])) (Nat.cast_nonneg _)

def digitSum (w : J → K) (d : J → Fin N) : K := ∑ j, (d j).val • w j

theorem digit_near [DecidableEq J] (hN : 0 < N) (w : J → K) (j : J) :
    Near (uni (J → Fin N)) (digitSum w) (w j) (N : ℝ)⁻¹ := by
  intro f hf
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  rw [uni_wgt,uni_wgt,digit_update j,digit_update j (fun t => f (digitSum w t))]
  rw [← uni_wgt, ← uni_wgt (fun d => 𝔼 a : Fin N, f (digitSum w (update d j a)))]
  apply wgt_close (uni_law _)
  intro d
  let C := ∑ n ∈ univ.erase j, (d n).val • w n
  have e (a : Fin N) : digitSum w (update d j a) = C + a.val • w j := by
    rw [digitSum,← sum_erase_add _ _ (mem_univ j),update_self]
    congr 1
    exact sum_congr rfl fun n hn => by rw [update_of_ne (mem_erase.mp hn).1]
  simp only [e]
  simpa only [add_smul,one_smul,add_assoc] using
    run_avg hN (fun t => f (C+t • w j)) (fun _ => hf _)

/-- Formula for the first coefficient of the three directions. -/
def coeff (r a b c : K) (e : Triple K) : K :=
  a^2 * bary a b c ((e.2.2-e.2.1)/r) (e.1+e.2.1-e.2.2) (-r*e.2.1) / (a-r)

/-- The actual coefficients used in the field computation. -/
theorem explicit_lifts (r a b c : K)
    (hr : r ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (har : a ≠ r) (hbr : b ≠ r) (hcr : c ≠ r)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (e : Triple K) :
    labels r (coeff r a b c e • axis a + coeff r b a c e • axis b +
      coeff r c a b e • axis c) = e := by
  obtain ⟨x,y,z⟩ := e
  let i := (z-y)/r
  let j := x+y-z
  let l := -r*y
  let A := bary a b c i j l
  let B := bary b a c i j l
  let C := bary c a b i j l
  have h : A+B+C = i ∧ a*A+b*B+c*C = j ∧ a^2*A+b^2*B+c^2*C = l := by
    have h1 := sub_ne_zero.mpr hab
    have h2 := sub_ne_zero.mpr hac
    have h3 := sub_ne_zero.mpr hbc
    dsimp only [A,B,C,bary]
    constructor
    · rw [show b-a = -(a-b) by ring, show c-a = -(a-c) by ring, show c-b = -(b-c) by ring]
      field_simp
      ring
    constructor <;> rw [show b-a = -(a-b) by ring, show c-a = -(a-c) by ring,
      show c-b = -(b-c) by ring] <;> field_simp <;> ring
  obtain ⟨h0,h1,h2⟩ := h
  change labels r ((a^2*A/(a-r)) • axis a + (b^2*B/(b-r)) • axis b +
    (c^2*C/(c-r)) • axis c) = (x,y,z)
  rw [labels_add,labels_add,other_shift _ _ ha hr har,other_shift _ _ hb hr hbr,
    other_shift _ _ hc hr hcr]
  change (a^2*A+b^2*B+c^2*C) = -r*y at h2
  change (a*A+b*B+c*C) = x+y-z at h1
  have h0' := (eq_div_iff hr).mp (show A+B+C = (z-y)/r from h0)
  ext <;> simp only [Prod.fst_add,Prod.snd_add]
  · linear_combination h0' + h1
  · field_simp
    linear_combination -h2
  · field_simp
    linear_combination r*h0' - h2

abbrev Request (I J : Type*) := I × I × I × I × J
abbrev Digit (I J : Type*) (N : ℕ) := Request I J → Fin N

def requests (r : I → K) (u : J → Triple K) (m : I) (t : Request I J) : K :=
  let i := t.1
  let j := t.2.1
  let k := t.2.2.1
  let l := t.2.2.2.1
  let e := u t.2.2.2.2
  if m = j then coeff (r i) (r j) (r k) (r l) e
  else if m = k then coeff (r i) (r k) (r j) (r l) e
  else if m = l then coeff (r i) (r l) (r j) (r k) e
  else 0

def digits (r : B → I → K) (u : B → J → Triple K)
    (b : B) (i : I) (s : Digit I J N) : K := digitSum (requests (r b) (u b) i) s

def digitLaw (B I J : Type*) [Fintype I] [Fintype J] (N : ℕ) :
    ScalarLaws B (fun _ : I => Digit I J N) := fun _ _ => uni _

theorem digit_law (hN : 0 < N) (b : B) (i : I) : IsLaw (digitLaw B I J N b i) := by
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  exact uni_law _

set_option maxHeartbeats 500000 in
theorem digit_test (hN : 0 < N) (r : B → I → K) (u : B → J → Triple K)
    (hr : ∀ b i, r b i ≠ 0) (ir : ∀ b, Injective (r b)) (b : B)
    {i j k l : I} (h : Apart i j k l) (d : J) :
    ShiftTest (digitLaw B I J N) r (digits r u) b i j k l (u b d) (N:ℝ)⁻¹ := by
  let c := fun n => requests (r b) (u b) n (i,j,k,l,d)
  have hc (n : I) := digit_near hN (requests (r b) (u b) n) (i,j,k,l,d)
  refine ⟨c j,c k,c l,?_,hc j,hc k,hc l⟩
  simp only [c,requests,if_true,if_neg (Ne.symm h.jk),if_neg (Ne.symm h.jl),
    if_neg (Ne.symm h.kl)]
  exact explicit_lifts _ _ _ _ (hr b i) (hr b j) (hr b k) (hr b l)
    ((ir b).ne h.ji) ((ir b).ne h.ki) ((ir b).ne h.li)
    ((ir b).ne h.jk) ((ir b).ne h.jl) ((ir b).ne h.kl) _

#print axioms digit_near
#print axioms explicit_lifts
#print axioms digit_test
end ConcreteF.Fluct
