import ConfineEnergySample

/-! # Low and high frequency estimates for the two named colors -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Confine

variable {A I : Type*} [Fintype A] [Fintype I] {q : A → ℝ}
  {P Q : A → Prop} {z : A → A → ℝ} {N : ℕ} {α : ℝ}

theorem low (pq : IsLaw q) (dis : ∀ i, P i → ¬Q i)
    (cap : ∀ a b, z a b ≤ flag (Q b)) (h : 4*N*mass q P ≤ 1) (h' : 4*N*mass q Q ≤ 1) :
    N*av2 q z/2 ≤ trialAvg N q P Q z := by
  rw [av2,div_eq_mul_inv,← mul_wgt,← wgt_mul]
  refine wgt_mono pq.nn fun a => ?_
  by_cases r : left z a
  · have t := mul_le_mul_of_nonneg_left (wgt_mono pq.nn (cap a)) (Nat.cast_nonneg N)
    have b := (div_le_div_of_nonneg_right t (by norm_num : (0:ℝ) ≤ 2)).trans
      (win_lower pq dis h h')
    rw [← div_eq_mul_inv]
    exact b.trans (mass_mono (pq.iid N).nn (fun _ e => ⟨r,e⟩))
  have t : wgt q (z a) ≤ 0 := pq.le (fun b => not_lt.mp fun e => r ⟨b,e⟩)
  exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg _) t) (by norm_num)).trans (mass_nn (pq.iid N).nn _)

theorem high (pq : IsLaw q) (z : A → A → ℝ) (ap : 0 < α) (h : 1 < 4*N*mass q Q) :
    16*α * av2 q z ≤ α^2 * fee q Q z + (256*N)*axis2 q z := by
  rw [av2,fee,axis2,← mul_wgt,← mul_wgt,← mul_wgt,← wgt_add]
  apply wgt_mono pq.nn
  intro a
  by_cases r : left z a
  · rw [flag_true r,one_mul]
    have pos : (0:ℝ) < N := by
      by_contra! ne
      linarith only [h,mul_nonpos_of_nonpos_of_nonneg ne (mass_nn pq.nn Q)]
    apply le_of_mul_le_mul_left _ pos
    linarith only [sq_nonneg (α-32*N*wgt q (z a)),mul_le_mul_of_nonneg_left h.le (sq_nonneg α)]
  have t : wgt q (z a) ≤ 0 := pq.le (fun b => not_lt.mp fun e => r ⟨b,e⟩)
  rw [flag_false r,zero_mul,mul_zero,zero_add]
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) t).trans (by positivity)

theorem point (pq : IsLaw q) (dis : ∀ i, P i → ¬Q i)
    (cap : ∀ a b, z a b ≤ flag (Q b))
    (ha : 0 < α) (hn : 0 < N) :
    16*α * av2 q z ≤ 32*α/N*trialAvg N q P Q z +
      α^2 * (fee q Q z + fee q P (Function.swap z)) +
      (256*N)*(axis2 q z + axis2 q (Function.swap z)) := by
  have f (Q : A → Prop) (z : A → A → ℝ) : 0 ≤ fee q Q z :=
    wgt_nn pq.nn fun _ => mul_nonneg (flag_nn _) (mass_nn pq.nn _)
  have s (z : A → A → ℝ) : 0 ≤ axis2 q z := wgt_nn pq.nn fun _ => sq_nonneg _
  have t : 0 ≤ trialAvg N q P Q z := wgt_nn pq.nn fun _ => mass_nn (pq.iid N).nn _
  have nd : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have a := mul_nonneg (show 0 ≤ 32*α/N by positivity) t
  have b := mul_nonneg (sq_nonneg α) (f P (Function.swap z))
  have c := mul_nonneg (sq_nonneg α) (f Q z)
  have d := mul_nonneg (show 0 ≤ 256*(N:ℝ) by positivity) (s z)
  have e := mul_nonneg (show 0 ≤ 256*(N:ℝ) by positivity) (s (Function.swap z))
  rcases le_or_gt (4*N*mass q Q) 1 with h'|h'
  · rcases le_or_gt (4*N*mass q P) 1 with h|h
    · have x : 16*α * av2 q z ≤ 32*α/N*trialAvg N q P Q z := by
        rw [div_mul_eq_mul_div,le_div_iff₀ nd]
        linarith only [mul_le_mul_of_nonneg_left (low pq dis cap h h') ha.le]
      linarith only [b,c,d,e,x]
    have eq : av2 q z = av2 q (Function.swap z) := swap q q z
    linarith only [a,c,d,high pq (Function.swap z) ha h,congrArg (fun x => 16*α*x) eq]
  linarith only [a,b,e,high pq z ha h']

theorem lower (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (pq : IsLaw q)
    (P Q : I → A → Prop) (Z : I → A → A → ℝ) (ha : 0 < α) (ha1 : α ≤ 1)
    (dis : ∀ i j, P i j → ¬Q i j) (cap : ∀ i a b, Z i a b ≤ flag (Q i b))
    (leftB : TrialBound w P Q Z) (rightB : TrialBound w Q P (fun i => Function.swap (Z i)))
    (total : 63/64*α ≤ wgt w (fun i => av2 q (Z i))) :
    2*(α^3/2^15) ≤ wgt w (fun i => axis2 q (Z i)) +
      wgt w (fun i => axis2 q (Function.swap (Z i))) := by
  let n := ⌈16/α⌉₊
  have lo : 16 ≤ (n:ℝ)*α := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hi : (n:ℝ)*α ≤ 17 := by
    have p := Nat.ceil_lt_add_one (show 0 ≤ 16/α by positivity)
    have t := (lt_div_iff₀ ha).mp (show (n:ℝ)-1 < 16/α by unfold n; linarith)
    linarith
  have pos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have rn : 0 < (n:ℝ) := Nat.cast_pos.mpr pos
  have t := wgt_mono hw (fun i => point pq (dis i) (cap i) ha pos)
  simp only [wgt_add,mul_wgt] at t
  have s := trial_bound w pq leftB n
  have f := fee_bound w hw pq dis leftB
  have g := fee_bound w hw pq (fun i j h k => dis i j k h) rightB
  have q1 : 32*α/n ≤ 2*α^2 := by
    rw [div_le_iff₀ rn]; linarith only [mul_le_mul_of_nonneg_right lo ha.le]
  by_contra! fail
  linarith only [t,mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 32*α/n),q1,
    mul_le_mul_of_nonneg_left f (sq_nonneg α),mul_le_mul_of_nonneg_left g (sq_nonneg α),
    mul_le_mul_of_nonneg_left total ha.le,mul_lt_mul_of_pos_left fail rn,
    mul_le_mul_of_nonneg_right hi (sq_nonneg α),sq_nonneg α]

#print axioms lower
end ConcreteF.Confine
