import FRMomEnergyHigh

/-!
# Averaging the triangle cover

Every successful triple has its colors in one of six orders. It either
pays the low-frequency cost for that order, or a pair of the other two
colors can be completed in a row of high frequency.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
    {q : A → ℝ} {r : B → ℝ} {s : C → ℝ} {N M : ℕ}

def low (q : A → ℝ) (r : B → ℝ) (s : C → ℝ) (N M : ℕ)
    (f : A → Fin 4) (g : B → Fin 4) (k : C → Fin 4) (j : Order)
    (a : A) (b : B) (c : C) : ℝ :=
  flag (rare N M (freq q f j.val.1) (freq r g j.val.2.1) (freq s k j.val.2.2)) *
  flag (f a = j.val.1 ∧ g b = j.val.2.1 ∧ k c = j.val.2.2)

theorem low_av (q : A → ℝ) (r : B → ℝ) (s : C → ℝ) (N M : ℕ)
    (f : A → Fin 4) (g : B → Fin 4) (k : C → Fin 4) (j : Order) :
    av q r s (low q r s N M f g k j) = cost q r s N M f g k j := by
  have e := av_test q r s (fun x => f x = j.val.1) (fun x => g x = j.val.2.1)
    (fun x => k x = j.val.2.2)
  unfold cost freq
  simp only [← e]
  simp only [av,low,mul_wgt,freq]

theorem cover (q : A → ℝ) (r : B → ℝ) (s : C → ℝ) (N M : ℕ)
    (f : A → Fin 4) (g : B → Fin 4) (k : C → Fin 4)
    (a : A) (b : B) (c : C) {z : ℝ} (hz : 0 ≤ z)
    (hi : z ≤ flag (tricolor (f a) (g b) (k c))) :
    z ≤ (∑ j, low q r s N M f g k j a b c) +
      flag (useful q N f (g b) (k c))*z +
      flag (useful r N g (k c) (f a))*z +
      flag (useful s M k (f a) (g b))*z := by
  have lp (j : Order) : 0 ≤ low q r s N M f g k j a b c :=
    mul_nonneg (flag_nn _) (flag_nn _)
  have l0 : 0 ≤ ∑ j, low q r s N M f g k j a b c := Finset.sum_nonneg fun j _ => lp j
  have fp := mul_nonneg (flag_nn (useful q N f (g b) (k c))) hz
  have gp := mul_nonneg (flag_nn (useful r N g (k c) (f a))) hz
  have kp := mul_nonneg (flag_nn (useful s M k (f a) (g b))) hz
  by_cases h1 : useful q N f (g b) (k c)
  · rw [flag_true h1, one_mul]
    linarith only [l0,gp,kp]
  by_cases h2 : useful r N g (k c) (f a)
  · rw [flag_true h2, one_mul]
    linarith only [l0,fp,kp]
  by_cases h3 : useful s M k (f a) (g b)
  · rw [flag_true h3, one_mul]
    linarith only [l0,fp,gp]
  rw [flag_false h1,flag_false h2,flag_false h3,zero_mul,add_zero,add_zero,add_zero]
  by_cases tr : tricolor (f a) (g b) (k c)
  · let j : Order := ⟨(f a,g b,k c),tr⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => low q r s N M f g k j a b c)
      (fun j _ => lp j) (Finset.mem_univ j))
    have tr' := (tricolor_rotate _ _ _).mp tr
    have tr'' := (tricolor_rotate _ _ _).mp tr'
    have lo : rare N M (freq q f j.val.1) (freq r g j.val.2.1)
        (freq s k j.val.2.2) :=
      ⟨le_of_not_gt (fun gt => h1 ⟨f a,gt,tr⟩),
       le_of_not_gt (fun gt => h2 ⟨g b,gt,tr'⟩),
       le_of_not_gt (fun gt => h3 ⟨k c,gt,tr''⟩)⟩
    rw [low,flag_true lo,flag_true (show f a = j.val.1 ∧ g b = j.val.2.1 ∧
        k c = j.val.2.2 from ⟨rfl,rfl,rfl⟩),one_mul]
    exact hi.trans (flag_le _)
  rw [flag_false tr] at hi
  exact hi.trans l0

def rot {D : Type*} (Z : A → B → C → D) (b : B) (c : C) (a : A) := Z a b c

theorem cover_av (pq : IsLaw q) (pr : IsLaw r) (ps : IsLaw s) (N M : ℕ)
    (f : A → Fin 4) (g : B → Fin 4) (k : C → Fin 4) (Z : A → B → C → ℝ)
    (hz : ∀ a b c, 0 ≤ Z a b c)
    (hi : ∀ a b c, Z a b c ≤ flag (tricolor (f a) (g b) (k c))) :
    av q r s Z ≤ (∑ j, cost q r s N M f g k j) +
      high q r s N f g k Z +
      high r s q N g k f (rot Z) +
      high s q r M k f g (rot (rot Z)) := by
  have hl (x : Order → A → B → C → ℝ) :
      av q r s (fun a b c => ∑ j, x j a b c) = ∑ j, av q r s (x j) := by
    simp only [av,wgt_sum]
  have hadd (x y : A → B → C → ℝ) :
      av q r s (fun a b c => x a b c + y a b c) = av q r s x + av q r s y := by
    simp only [av,wgt_add]
  have aux := av_mono pq pr ps
    (fun a b c => cover q r s N M f g k a b c (hz a b c) (hi a b c))
  rw [hadd,hadd,hadd,hl] at aux
  simp only [low_av] at aux
  apply aux.trans_eq
  unfold high
  congr 1
  · congr 1
    exact av_rotate _ _ _ _
  · rw [av_rotate q r s, av_rotate r s q]
    rfl

theorem cover_total (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pq : IsLaw q) (pr : IsLaw r) (ps : IsLaw s)
    (f : I → A → Fin 4) (g : I → B → Fin 4) (k : I → C → Fin 4)
    (Z : I → A → B → C → ℝ)
    (hz : ∀ i, 0 < w i → ∀ a b c, 0 ≤ Z i a b c)
    (hi : ∀ i, 0 < w i → ∀ a b c, Z i a b c ≤ flag (tricolor (f i a) (g i b) (k i c)))
    (n : 0 < N) (m : 0 < M)
    (hs : ∀ (x : Fin N → A) (y : Fin N → B) (z : Fin M → C),
      mass w (fun i => allActive (sampleColors (f i) (g i) (k i) x y z)) ≤
        9*(N:ℝ)*(M:ℝ)) :
    wgt w (fun i => av q r s (Z i)) ≤ 432/(N:ℝ) +
      wgt w (fun i => high q r s N (f i) (g i) (k i) (Z i)) +
      wgt w (fun i => high r s q N (g i) (k i) (f i) (rot (Z i))) +
      wgt w (fun i => high s q r M (k i) (f i) (g i) (rot (rot (Z i)))) := by
  let H := fun i => (∑ j, cost q r s N M (f i) (g i) (k i) j) +
      high q r s N (f i) (g i) (k i) (Z i) +
      high r s q N (g i) (k i) (f i) (rot (Z i)) +
      high s q r M (k i) (f i) (g i) (rot (rot (Z i)))
  have e : wgt w (fun i => av q r s (Z i)) ≤ wgt w H := by
    apply Finset.sum_le_sum
    intro i _
    rcases (hw i).eq_or_lt with a|a
    · rw [← a,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (cover_av pq pr ps N M _ _ _ _ (hz i a) (hi i a)) a.le
  unfold H at e
  simp only [wgt_add,wgt_sum] at e
  apply e.trans
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  apply le_trans (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => rare_cost w hw pq pr ps f g k n m hs j))
  rw [Finset.sum_const,Finset.card_univ,six_orders,nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

#print axioms cover_av
#print axioms cover_total

end ConcreteF.TriEnergy
