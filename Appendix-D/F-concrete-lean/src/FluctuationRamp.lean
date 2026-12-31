import FluctuationP

/-!
# Testing one empirical frequency near zero or one

A scalar Lipschitz comparison suffices for all the ramps of Note P.
Weights form a finite subprobability. All error costs are measured
per request, without restricting the total number of requests.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
open Finset
noncomputable section
namespace ConcreteF.Fluct

variable {B : Type*} [Fintype B]
variable (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (sub : ∑ b, μ b ≤ 1)

def Compare (p : B → ℝ) (E : B → Prop) (a : ℝ) : Prop :=
  ∀ w : ℝ → ℝ, (∀ x, w x ∈ Set.Icc (0:ℝ) 1) →
    (∀ x y, a * |w x - w y| ≤ |x-y|) →
    |wgt μ (fun b => w (p b) * (flag (E b) - p b))| ≤ a

def ramp (a s x : ℝ) := max 0 (min 1 ((s+a-x)/a))

theorem ramp_unit (a s x : ℝ) : ramp a s x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_lo {a s x : ℝ} (ha : 0 < a) (h : x ≤ s) : ramp a s x = 1 := by
  have e : 1 ≤ (s+a-x)/a := (le_div_iff₀ ha).mpr (by linarith)
  rw [ramp,min_eq_left e,max_eq_right zero_le_one]

theorem ramp_hi {a s x : ℝ} (ha : 0 < a) (h : s+a ≤ x) : ramp a s x = 0 := by
  have e := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha.le
  exact max_eq_left ((min_le_right _ _).trans e)

theorem ramp_lip {a : ℝ} (ha : 0 < a) (s x y : ℝ) :
    a * |ramp a s x - ramp a s y| ≤ |x-y| := by
  have t : |ramp a s x - ramp a s y| ≤ |(s+a-x)/a - (s+a-y)/a| := by
    unfold ramp
    generalize (s+a-x)/a = u
    generalize (s+a-y)/a = v
    have h₁ := le_abs_self (u-v)
    have h₂ := neg_le_abs (u-v)
    have h₀ := abs_nonneg (u-v)
    rcases le_total u 1 with hu|hu <;> rcases le_total v 1 with hv|hv <;>
      rcases le_total u 0 with a|a <;> rcases le_total v 0 with b|b <;>
      simp only [min_eq_left,min_eq_right,max_eq_left,max_eq_right,hu,hv,a,b,zero_le_one] <;>
      rw [abs_le] <;> constructor <;> linarith
  refine (mul_le_mul_of_nonneg_left t ha.le).trans_eq ?_
  rw [← sub_div,show s+a-x-(s+a-y) = y-x by ring,abs_div,abs_of_pos ha,abs_sub_comm y x]
  field_simp

theorem compare_compl {p : B → ℝ} {E : B → Prop} {a : ℝ} (h : Compare μ p E a) :
    Compare μ (fun b => 1-p b) (fun b => ¬ E b) a := by
  intro w unit lip
  have k := h (fun x => w (1-x)) (fun x => unit _) (fun x y => by
    simpa only [show 1-x-(1-y) = y-x by ring,abs_sub_comm y x] using lip (1-x) (1-y))
  have e (b : B) : flag (¬E b) - (1-p b) = -(flag (E b)-p b) := by
    rw [flag_not];ring
  simp only [e,wgt,mul_neg,sum_neg_distrib,abs_neg]
  exact k

include hμ sub in
theorem wgt_bound {f : B → ℝ} {u : ℝ} (hu : 0 ≤ u) (h : ∀ b, f b ≤ u) :
    wgt μ f ≤ u := by
  refine (wgt_mono hμ (g := fun _ => u) h).trans ?_
  rw [wgt,←sum_mul]
  exact mul_le_of_le_one_left hu sub

include hμ sub in
theorem low_occurrence {p : B → ℝ} {E : B → Prop} {a s : ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) (h : Compare μ p E a) :
    mass μ (fun b => E b ∧ p b ≤ s) ≤ s + 2*a := by
  let f := ramp a s
  have per (b : B) : flag (E b ∧ p b ≤ s) ≤ f (p b) * flag (E b) := by
    by_cases h : p b ≤ s
    · simp [f,ramp_lo ha h,h]
    rw [flag_false (fun z => h z.2)]
    exact mul_nonneg (ramp_unit _ _ _).1 (flag_nn _)
  have small (b : B) : f (p b) * p b ≤ s+a := by
    rcases le_total (s+a) (p b) with u|u
    · rw [show f (p b) = 0 from ramp_hi ha u,zero_mul]
      linarith
    exact (mul_le_mul_of_nonneg_left u (ramp_unit _ _ _).1).trans
      (mul_le_of_le_one_left (by linarith : 0 ≤ s+a) (ramp_unit _ _ _).2)
  have cmp := (abs_le.mp (h f (ramp_unit _ _) (ramp_lip ha s))).2
  have est := wgt_bound μ hμ sub (add_nonneg hs ha.le) small
  refine (wgt_mono hμ per).trans ?_
  simp only [wgt,mul_sub,sum_sub_distrib] at cmp est ⊢
  linarith only [cmp,est]

include hμ sub in
theorem high_failure {p : B → ℝ} {E : B → Prop} {a s : ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) (h : Compare μ p E a) :
    mass μ (fun b => ¬E b ∧ 1-s ≤ p b) ≤ s + 2*a :=
  (mass_mono hμ (fun _ v => ⟨v.1,by linarith only [v.2]⟩)).trans
    (low_occurrence μ hμ sub ha hs (compare_compl μ h))

include hμ sub in
theorem markov_failure {p : B → ℝ} {E G : B → Prop} {a s L : ℝ}
    (ha : 0 < a) (hs : 0 < s) (h : Compare μ p E a)
    (hp : ∀ b, p b ≤ 1)
    (err : wgt μ (fun b => flag (G b) * (1-p b)) ≤ L) :
    mass μ (fun b => G b ∧ ¬ E b) ≤ L/s + (s+2*a) := by
  let J := fun b => G b ∧ s < 1-p b
  have bad : mass μ J ≤ L/s := by
    rw [le_div_iff₀ hs]
    change wgt μ (fun b => flag (J b)) * s ≤ _
    rw [← wgt_mul]
    refine (wgt_mono hμ ?_).trans err
    intro b
    by_cases hj : J b
    · rw [flag_true hj,flag_true hj.1,one_mul,one_mul]
      exact hj.2.le
    rw [flag_false hj,zero_mul]
    exact mul_nonneg (flag_nn _) (sub_nonneg.mpr (hp b))
  refine le_trans ?_ (add_le_add bad (high_failure μ hμ sub ha hs.le h))
  refine le_trans (mass_mono hμ ?_) (mass_union_le hμ _ _)
  intro b hb
  rcases lt_or_ge s (1-p b) with l|l
  · exact Or.inl ⟨hb.1,l⟩
  · exact Or.inr ⟨hb.2,by linarith only [l]⟩

#print axioms low_occurrence
#print axioms high_failure
#print axioms markov_failure
end ConcreteF.Fluct
