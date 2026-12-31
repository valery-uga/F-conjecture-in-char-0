import FRMomEnergyLaw

/-!
# The finite variance argument on the rows of a transversal

The row profiles are functions on a finite subprobability space B.
The sample space A selects a transversal with the given probability law.
We use only one-point and two-point tests, before summing over rows.
-/
open scoped BigOperators Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Row

variable {A B H : Type*} [Fintype A] [Fintype B]

theorem weighted_sub (w f g : B → ℝ) :
    wgt w (fun t => f t - g t) = wgt w f - wgt w g := by
  simp only [wgt,mul_sub,Finset.sum_sub_distrib]

theorem weighted_cauchy (w : B → ℝ) (hw : ∀ t, 0 ≤ w t) (sub : ∑ t, w t ≤ 1)
    (W : B → ℝ) (hW : ∀ t, W t ∈ Set.Icc (0:ℝ) 1) (u : B → ℝ) :
    (wgt w (fun t => W t * u t))^2 ≤ wgt w (fun t => W t * (u t)^2) := by
  let c := wgt w (fun t => W t * u t)
  have small : wgt w W ≤ 1 :=
    (Finset.sum_le_sum fun t _ => mul_le_of_le_one_right (hw t) (hW t).2).trans sub
  have h : wgt w (fun t => (2*c)*(W t*u t)) ≤
      wgt w (fun t => W t*(u t)^2 + W t*c^2) := by
    refine wgt_mono hw (fun t => ?_)
    have e := mul_nonneg (hW t).1 (sq_nonneg (u t - c))
    linarith only [show 2*c*(W t*u t) + W t*(u t-c)^2 =
      W t*(u t)^2 + W t*c^2 by ring,e]
  rw [mul_wgt,wgt_add,wgt_mul] at h
  have h' := mul_le_of_le_one_left (sq_nonneg c) small
  change 2*c*c ≤ _ at h
  change c^2 ≤ _
  linarith only [h,h']

/-- The affine calculation from the second moment to the first. -/
theorem variance_to_count {a c d e : ℝ}
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (small : e ≤ 1)
    (sq : c^2 ≤ d) (main : a^2*d ≤ c+e) : c ≤ 2 / a^2 := by
  have pos := ha.1
  have aa : a^2 ≤ 1 := by nlinarith only [pos,ha.2]
  rw [le_div_iff₀ (by positivity : 0 < a^2)]
  by_contra! big
  have cp : 0 < c := pos_of_mul_pos_left (by linarith : 0 < c*a^2) (sq_nonneg _)
  have cc : 2 < c := big.trans_le (mul_le_of_le_one_right cp.le aa)
  have lo := mul_lt_mul_of_pos_right big cp
  have hi := (mul_le_mul_of_nonneg_left sq (sq_nonneg a)).trans main
  linarith only [cc,lo,hi,small,show c*a^2*c = a^2*c^2 by ring]

variable {w : B → ℝ} {q : A → ℝ} {p : H → B → ℝ}
    {X : A → H → B → ℝ} {W : B → ℝ} {e : ℝ}

private theorem cov_identity (hq : IsLaw q) (f g : A → ℝ) (b c : ℝ) :
    wgt q (fun s => (f s - b)*(g s - c)) =
      wgt q (fun s => f s * g s) - b*c + c*(b-wgt q f) + b*(c-wgt q g) := by
  have eq (s : A) : (f s-b)*(g s-c) = f s*g s - b*c + c*(b-f s) + b*(c-g s) := by ring
  simp_rw [eq]
  simp only [wgt_add,weighted_sub,mul_wgt,hq.const]

/-- Diagonal terms have one additional copy of their predicted frequency.
Off the diagonal, the product test and the two single tests suffice. -/
theorem row_covariance (hw : ∀ t, 0 ≤ w t) (hq : IsLaw q)
    (hX : ∀ s i t, X s i t = 0 ∨ X s i t = 1)
    (hW : ∀ t, W t ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ e)
    (diag : ∀ i, wgt w (fun t => W t * (wgt q (fun s => X s i t) - p i t)) ≤ e)
    (single : ∀ i j, wgt w (fun t =>
      W t * p j t * (p i t - wgt q (fun s => X s i t))) ≤ e)
    (pair : ∀ i j, i ≠ j → wgt w (fun t =>
      W t * (wgt q (fun s => X s i t * X s j t) - p i t * p j t)) ≤ 3*e)
    (i j : H) :
    wgt w (fun t => W t * wgt q (fun s => (X s i t - p i t)*(X s j t - p j t))) ≤
      (if i = j then wgt w (fun t => W t * p i t) else 0) + 5*e := by
  let m := if i = j then wgt w (fun t => W t * p i t) else 0
  have joint : wgt w (fun t =>
      W t * (wgt q (fun s => X s i t * X s j t) - p i t * p j t)) ≤ m + 3*e := by
    by_cases ij : i = j
    · subst j
      have sq (s : A) (t : B) : X s i t * X s i t = X s i t := by
        rcases hX s i t with z|z <;> simp [z]
      simp only [sq,m,if_true]
      refine le_trans ?_ (add_le_add le_rfl ((diag i).trans (by linarith only [he] : e ≤ 3*e)))
      rw [← wgt_add]
      refine wgt_mono hw (fun t => ?_)
      rw [← mul_add, add_sub_cancel]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_self_nonneg _)) (hW t).1
    · simpa only [m,if_neg ij,zero_add] using pair i j ij
  have split (t : B) :
      W t * wgt q (fun s => (X s i t - p i t)*(X s j t - p j t)) =
      W t * (wgt q (fun s => X s i t * X s j t) - p i t * p j t) +
      W t * p j t * (p i t - wgt q (fun s => X s i t)) +
      W t * p i t * (p j t - wgt q (fun s => X s j t)) := by
    rw [cov_identity hq (fun s => X s i t) (fun s => X s j t)]
    ring
  simp_rw [split]
  rw [wgt_add,wgt_add]
  exact (add_le_add (add_le_add joint (single i j)) (single j i)).trans_eq
    (show m + 3*e + e + e = m + 5*e by ring)

variable [Fintype H]

theorem upper_variance (hw : ∀ t, 0 ≤ w t) (hq : IsLaw q)
    (hX : ∀ s i t, X s i t = 0 ∨ X s i t = 1)
    (hW : ∀ t, W t ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ e)
    (diag : ∀ i, wgt w (fun t => W t * (wgt q (fun s => X s i t) - p i t)) ≤ e)
    (single : ∀ i j, wgt w (fun t =>
      W t * p j t * (p i t - wgt q (fun s => X s i t))) ≤ e)
    (pair : ∀ i j, i ≠ j → wgt w (fun t =>
      W t * (wgt q (fun s => X s i t * X s j t) - p i t * p j t)) ≤ 3*e) :
    wgt w (fun t => W t * wgt q (fun s => ((∑ i, X s i t) - ∑ i, p i t)^2)) ≤
    wgt w (fun t => W t * ∑ i, p i t) + 5*(Fintype.card H:ℝ)^2*e := by
  let term (i j : H) (s : A) (t : B) := (X s i t - p i t)*(X s j t - p j t)
  have expand (s : A) (t : B) :
      ((∑ i, X s i t) - ∑ i, p i t)^2 = ∑ i, ∑ j, term i j s t := by
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    simp only [term,Finset.mul_sum]
  simp_rw [expand]
  simp only [wgt_sum, Finset.mul_sum]
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      row_covariance hw hq hX hW he diag single pair i j
  refine sum.trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

#print axioms weighted_cauchy
#print axioms upper_variance
end ConcreteF.Row
