import SpectralRelative

/-!
# Products of auxiliary multipliers on disjoint cuts

At a fixed place, all but at most one factor of the ideal product equal
one. The errors of all the local lifts are estimated independently of
the number of available test multipliers.
-/

open scoped Classical BigOperators
open ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {G k S J : Type*} [CommGroup G] [Field k] [Fintype S] [Fintype J]

omit [Fintype S] in
theorem unit_prod (V : Finset S) (f : S → kˣ) :
    (↑(∏ v ∈ V, f v) : k) = ∏ v ∈ V, (f v : k) := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert v V hv ih =>
    rw [Finset.prod_insert hv,Finset.prod_insert hv,Units.val_mul,ih]

theorem mask_value (f : S → kˣ) (C : Cut S) :
    (maskProd f C).val = ∏ v, if C v then (f v : k) else 1 := by
  rw [maskProd,unit_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases C v <;> rfl

omit [Fintype S] in
theorem unit_depth {w : k} {e : ℕ} (V : Finset S) (f : S → kˣ)
    (h : ∀ v, RatFunc.C (f v:k) ∈ opSet w e) :
    RatFunc.C (∏ v ∈ V, f v).val ∈ opSet w (e+V.card) := by
  induction V using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Units.val_one,map_one]; exact opSet_one _ _
  | @insert v V hv ih =>
    rw [Finset.prod_insert hv,Finset.card_insert_of_notMem hv,← Nat.add_assoc,
      Units.val_mul,map_mul]
    exact opSet_mul (opSet_mono _ (Nat.le_add_right _ _) (h v)) ih

theorem mask_depth {w : k} {e : ℕ} (f : S → kˣ) (C : Cut S)
    (h : ∀ v, RatFunc.C (f v:k) ∈ opSet w e) :
    RatFunc.C (maskProd f C).val ∈ opSet w (e+Fintype.card S) := by
  rw [← Finset.card_univ,maskProd]
  apply unit_depth
  intro v
  split
  · exact h _
  rw [Units.val_one,map_one]; exact opSet_one _ _

theorem unit_ratio (a b : kˣ) : ((a/b:kˣ):k) = (a:k)/(b:k) := by
  rw [div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val,div_eq_mul_inv]

theorem auxiliary_depth {w : k} {d e : ℕ} {a : kˣ} (C : Cut S)
    {f : S → kˣ} (ha : RatFunc.C (a:k) ∈ opSet w d)
    (h : ∀ v, RatFunc.C (f v:k) ∈ opSet w e) (de : d ≤ e) :
    RatFunc.C (auxiliary a C f).val ∈ opSet w (e+Fintype.card S+1) := by
  rw [auxiliary,unit_ratio,map_div₀]
  exact opSet_div (opSet_mono _ (by omega) ha) (mask_depth f _ h)

omit [Fintype S] in
theorem unique_close (p : AbsoluteValue k ℝ) (C : J → Cut S) (v : S)
    (a : J → kˣ) (H : Cut J) {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ i j w, C i w = true → C j w = true → i = j)
    (hc : ∀ j, C j v = true → p ((a j:k)-1) ≤ r) :
    p ((maskProd (fun j => if C j v then a j else 1) H).val -1) ≤ r := by
  rw [maskProd]
  by_cases h : ∃ i, C i v = true
  · obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [if_pos hi]
      cases H i
      · simpa using hr
      exact hc i hi
    intro j _ ne
    rw [if_neg (fun t => ne (hd j i _ t hi))]
    simp
  push Not at h
  simpa [h] using hr

theorem ideal_mask (a : G) (C : Cut S) (v : S) :
    maskProd (fun j => if j = v then a else 1) (complementCut C) =
      if C v then 1 else a := by
  rw [maskProd, Finset.prod_eq_single_of_mem v (Finset.mem_univ _)]
  · cases h : C v <;> simp [complementCut,h]
  intro i _ ne
  simp [ne]

theorem auxiliary_error (a : kˣ) (C : Cut S) (v : S) (f : S → kˣ) :
    ((auxiliary a C f).val / ((if C v then a else 1 : kˣ) : k)) =
    ∏ j : S, if !C j then ((if j = v then a else 1 : kˣ) : k) / (f j:k) else 1 := by
  have e : auxiliary a C f / (if C v then a else 1 : kˣ) =
      maskProd (fun j => if j=v then a else 1) (complementCut C) /
      maskProd f (complementCut C) := by
    rw [auxiliary,ideal_mask]
    cases C v <;> simp [div_eq_mul_inv,mul_comm,mul_left_comm]
  have u := congrArg (Units.val : kˣ → k) e
  rw [unit_ratio,unit_ratio,mask_value,mask_value,
    ← Finset.prod_div_distrib] at u
  refine u.trans (Finset.prod_congr rfl ?_)
  intro j _
  cases h : C j <;> simp [complementCut,h]

theorem auxiliary_close (p : AbsoluteValue k ℝ) (a : kˣ) (C : Cut S) (v : S)
    (f : S → kˣ) {r : ℝ} (hr : 0 ≤ r) (total : 2*(Fintype.card S:ℝ)*r ≤ 1)
    (hf : ∀ j, p (((if j = v then a else 1 : kˣ) : k)/(f j:k)-1) ≤ r) :
    p ((auxiliary a C f).val / ((if C v then a else 1 : kˣ) : k) - 1) ≤
      2*(Fintype.card S:ℝ)*r := by
  rw [auxiliary_error, ← Finset.card_univ]
  apply prod_one p _ _ hr
  · simpa using total
  intro j _
  split
  · exact hf j
  simpa using hr

theorem aux_product_close (p : AbsoluteValue k ℝ)
    (C : J → Cut S) (v : S) (a : J → kˣ) (H : Cut J)
    (f : J → S → kˣ) {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (total : 2*(Fintype.card S:ℝ)*r ≤ 1)
    (wide : 2*(Fintype.card J:ℝ)*(2*(Fintype.card S:ℝ)*r) ≤ 1)
    (hd : ∀ i j w, C i w = true → C j w = true → i = j)
    (hc : ∀ j, C j v = true → p ((a j:k)-1) ≤ b)
    (hf : ∀ j i, p (((if i = v then a j else 1 : kˣ) : k)/(f j i:k)-1) ≤ r) :
    p ((maskProd (fun j => auxiliary (a j) (C j) (f j)) H).val - 1) ≤
      2*b + 2*(Fintype.card J:ℝ)*(2*(Fintype.card S:ℝ)*r) := by
  let y := maskProd (fun j => auxiliary (a j) (C j) (f j)) H
  let d := maskProd (fun j => if C j v then a j else (1:kˣ)) H
  have e : p ((y:k)/(d:k)-1) ≤ 2*(Fintype.card J:ℝ)*(2*(Fintype.card S:ℝ)*r) := by
    unfold y d
    rw [mask_value,mask_value,← Finset.card_univ]
    apply prod_relative_real p _ _ _ (by positivity)
    · simpa using wide
    intro j _
    cases H j
    · simpa using (show (0:ℝ) ≤ 2*(Fintype.card S:ℝ)*r by positivity)
    exact auxiliary_close p _ _ _ _ hr total (hf j)
  have t := times_close p (unique_close p C v a H hb hd hc) e wide
  change p ((d:k)*((y:k)/(d:k))-1) ≤ _ at t
  rw [mul_div_cancel₀ _ d.ne_zero] at t
  exact t

#print axioms auxiliary_depth
#print axioms aux_product_close
end ConcreteF.TriEnergy.Spectral
