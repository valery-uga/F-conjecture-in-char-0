import FRMom

/-!
# Finite triangle energy. Weighted samples

The sampler for Note G uses independent lists of a fixed length with
replacement. This variant needs only deterministic bounds for tricolor
events and makes no assumption that the underlying weights are rational.
-/

open scoped BigOperators Classical
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

/-- A probability law on an arbitrary finite sample set. -/
structure IsLaw (q : A → ℝ) : Prop where
  nn : ∀ i, 0 ≤ q i
  total : ∑ i, q i = 1

variable {q : A → ℝ}

theorem swap (w : I → ℝ) (q : A → ℝ) (f : I → A → ℝ) :
    wgt w (fun i => wgt q (f i)) = wgt q (fun a => wgt w (fun i => f i a)) := by
  simp only [wgt, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _))

theorem wgt_sum (w : I → ℝ) (f : A → I → ℝ) :
    wgt w (fun i => ∑ a, f a i) = ∑ a, wgt w (f a) := by
  simp only [wgt, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem wgt_congr (w : I → ℝ) {f g : I → ℝ} (e : ∀ i, f i = g i) :
    wgt w f = wgt w g := congrArg (wgt w) (funext e)

theorem IsLaw.const (hq : IsLaw q) (b : ℝ) : wgt q (fun _ => b) = b := by
  rw [wgt, ← Finset.sum_mul, hq.total, one_mul]

theorem IsLaw.le (hq : IsLaw q) {f : A → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) :
    wgt q f ≤ c := (wgt_mono hq.nn (g := fun _ => c) h).trans_eq (hq.const c)

theorem IsLaw.compl (hq : IsLaw q) (P : A → Prop) :
    mass q (fun a => ¬P a) = 1 - mass q P := by
  simp only [mass, flag_not, mul_sub, mul_one, Finset.sum_sub_distrib, hq.total]

theorem IsLaw.mass_le (hq : IsLaw q) (P : A → Prop) :
    mass q P ≤ 1 := hq.le (fun _ => flag_le _)

def sample (q : A → ℝ) (N : ℕ) (x : Fin N → A) : ℝ :=
  ∏ j, q (x j)

theorem IsLaw.iid (hq : IsLaw q) (N : ℕ) : IsLaw (sample q N) := by
  constructor
  · intro x
    exact Finset.prod_nonneg (fun _ _ => hq.nn _)
  · rw [show (∑ x, TriEnergy.sample q N x) = ∏ _j : Fin N, ∑ a, q a from
          (Fintype.prod_sum (κ := fun _ : Fin N => A) (fun _ a => q a)).symm]
    simp [hq.total]

theorem sample_all (q : A → ℝ) (P : A → Prop) (N : ℕ) :
    mass (sample q N) (fun f => ∀ j, P (f j)) = mass q P ^ N := by
  have h (f : Fin N → A) :
      flag (∀ j, P (f j)) = ∏ j, flag (P (f j)) := by
    by_cases g : ∀ j, P (f j)
    · exact (flag_true g).trans (Finset.prod_eq_one fun j _ => flag_true (g j)).symm
    rw [flag_false g]
    obtain ⟨j,hj⟩ := not_forall.mp g
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (flag_false hj)).symm
  have prod := Fintype.prod_sum (κ := fun _ : Fin N => A) (fun _ a => q a * flag (P a))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at prod
  simp only [mass, sample, h, ← Finset.prod_mul_distrib, ← prod]

theorem IsLaw.sample_hit (hq : IsLaw q) (P : A → Prop) (N : ℕ) :
    mass (sample q N) (hit P) = 1 - (1 - mass q P)^N := by
  have e := (hq.iid N).compl (hit P)
  simp only [hit, not_exists, sample_all q (fun a => ¬P a), hq.compl P] at e
  linarith

theorem IsLaw.hit_lower (hq : IsLaw q) (P : A → Prop) {N : ℕ}
    (hN : 0 < N) (hr : mass q P ≤ 1 / (N : ℝ)) :
    (N : ℝ) * mass q P / 2 ≤ mass (sample q N) (hit P) := by
  rw [hq.sample_hit]
  set r := mass q P
  have p : 0 ≤ r := mass_nn hq.nn P
  have r1 : r ≤ 1 := hq.mass_le P
  have rN : (N : ℝ) * r ≤ 1 :=
    (mul_comm _ _).trans_le ((le_div_iff₀ (Nat.cast_pos.mpr hN)).mp hr)
  have aux : (1 + (N : ℝ)*r)*(1-r)^N ≤ 1 := by
    calc
      _ ≤ (1+r)^N*(1-r)^N :=
        mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith) N)
          (pow_nonneg (sub_nonneg.mpr r1) _)
      _ = ((1+r)*(1-r))^N := (mul_pow _ _ _).symm
      _ ≤ 1^N := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith))
                      (by nlinarith [sq_nonneg r]) N
      _ = 1 := one_pow _
  have hpos : 0 ≤ 1-(1-r)^N := sub_nonneg.mpr
    (pow_le_one₀ (by linarith) (by linarith))
  nlinarith [mul_nonneg (sub_nonneg.mpr rN) hpos]

variable {C : Type*} [Fintype C]

def av (q : A → ℝ) (r : B → ℝ) (s : C → ℝ) (z : A → B → C → ℝ) : ℝ :=
  wgt q fun a => wgt r fun b => wgt s fun c => z a b c

theorem av_fubini (w : I → ℝ) (q : A → ℝ) (r : B → ℝ) (s : C → ℝ)
    (z : I → A → B → C → ℝ) :
    wgt w (fun i => av q r s (z i)) =
      av q r s (fun a b c => wgt w (fun i => z i a b c)) := by
  unfold av
  rw [swap w q]
  apply wgt_congr
  intro a
  rw [swap w r]
  apply wgt_congr
  intro b
  exact swap w s (fun i c => z i a b c)

theorem av_rotate (q : A → ℝ) (r : B → ℝ) (s : C → ℝ) (z : A → B → C → ℝ) :
    av q r s z = av r s q (fun b c a => z a b c) := by
  unfold av
  rw [swap q r]
  exact wgt_congr r fun b => swap q s (fun a c => z a b c)

theorem av_mono {r : B → ℝ} {s : C → ℝ} (p : IsLaw q) (p' : IsLaw r) (p'' : IsLaw s)
    {z z' : A → B → C → ℝ} (le : ∀ a b c, z a b c ≤ z' a b c) :
    av q r s z ≤ av q r s z' :=
  wgt_mono p.nn fun a => wgt_mono p'.nn fun b => wgt_mono p''.nn fun c => le a b c

theorem av_test (q : A → ℝ) (r : B → ℝ) (s : C → ℝ)
    (P : A → Prop) (Q : B → Prop) (T : C → Prop) :
    av q r s (fun a b c => flag (P a ∧ Q b ∧ T c)) = mass q P * mass r Q * mass s T := by
  simp only [av, flag_and, mul_wgt, wgt_mul, mul_assoc]
  rfl

theorem success_cap (w : I → ℝ) {r : B → ℝ} {s : C → ℝ}
    (p : IsLaw q) (p' : IsLaw r) (p'' : IsLaw s)
    (P : I → A → Prop) (Q : I → B → Prop) (T : I → C → Prop)
    {b : ℝ} (h : ∀ x y z, mass w (fun i => P i x ∧ Q i y ∧ T i z) ≤ b) :
    wgt w (fun i => mass q (P i) * mass r (Q i) * mass s (T i)) ≤ b := by
  simp_rw [← av_test]
  rw [av_fubini]
  exact p.le fun x => p'.le fun y => p''.le fun z => h x y z

#print axioms IsLaw.hit_lower
#print axioms success_cap

end ConcreteF.TriEnergy
