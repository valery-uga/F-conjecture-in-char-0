import FRMomEnergyCover

/-!
# Positive subevents of tricolored triangles

A fixed number of independent samples on each row replaces Bernoulli
thinning. For a given ordered pair of other entries, the remaining
position can be chosen abundantly or it cannot. Averaging the two bounds
and completing a square gives the lower estimates for both types of triangle.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

def samples (α : ℝ) := ⌈1024 / α⌉₊

theorem samples_spec {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) :
    1 < samples α ∧ 1024 ≤ (samples α : ℝ)*α ∧ (samples α : ℝ)*α ≤ 1025 := by
  have h := (div_le_iff₀ ha).mp (Nat.le_ceil ((1024:ℝ) / α))
  have s := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1024/α)
  have t := (lt_div_iff₀ ha).mp (show (samples α : ℝ) - 1 < 1024/α by
    unfold samples; linarith)
  unfold samples at t ⊢
  refine ⟨?_,h,by linarith⟩
  by_contra! bad
  have le : (↑⌈1024/α⌉₊ : ℝ) ≤ 1 := by exact_mod_cast bad
  nlinarith

private theorem numeric {α n Z x y z A B C : ℝ} (ha : 0 < α)
    (pn : 0 < n) (l : 1024 ≤ n*α) (u : n*α ≤ 1025)
    (total : 63/64*α ≤ Z) (cov : Z ≤ 432/n + x + y + z)
    (h1 : 24*α*x ≤ α^2*2 + 144*n*A)
    (h2 : 24*α*y ≤ α^2*2 + 144*n*B)
    (h3 : 24*α*z ≤ α^2*2 + 144*n*C) :
    3*(α^3/2^16) ≤ A+B+C := by
  have low : 432/n ≤ 27*α/64 := (div_le_iff₀ pn).mpr (by linarith only [l])
  have high : 9/16*α ≤ x+y+z := by linarith only [low,total,cov]
  by_contra! b
  have r := mul_lt_mul_of_pos_left b pn
  have p := mul_le_mul_of_nonneg_right u (sq_nonneg α)
  have q := mul_le_mul_of_nonneg_left high ha.le
  linarith only [r,p,q,h1,h2,h3,sq_pos_of_pos ha]

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
    {q : A → ℝ} {r : B → ℝ} {s : C → ℝ} {N M : ℕ}

private theorem lower (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pq : IsLaw q) (pr : IsLaw r) (ps : IsLaw s)
    (f : I → A → Fin 4) (g : I → B → Fin 4) (k : I → C → Fin 4)
    (Z : I → A → B → C → ℝ)
    (hz : ∀ i, 0 < w i → ∀ a b c, 0 ≤ Z i a b c)
    (hi : ∀ i, 0 < w i → ∀ a b c, Z i a b c ≤ flag (tricolor (f i a) (g i b) (k i c)))
    {α : ℝ} (ha : 0 < α)
    (n : 0 < N) (l : 1024 ≤ (N:ℝ)*α) (u : (N:ℝ)*α ≤ 1025)
    (m : M = 1 ∨ M = N)
    (cap : ∀ a b c, mass w (fun i => tricolor (f i a) (g i b) (k i c)) ≤ 2)
    (hs : ∀ (x : Fin N → A) (y : Fin N → B) (z : Fin M → C),
      mass w (fun i => allActive (sampleColors (f i) (g i) (k i) x y z)) ≤
        9*(N:ℝ)*(M:ℝ))
    (total : 63/64*α ≤ wgt w (fun i => av q r s (Z i))) :
    3*(α^3/2^16) ≤ wgt w (fun i => axis q r s (Z i)) +
      wgt w (fun i => axis r s q (rot (Z i))) +
      (if M = 1 then 0 else wgt w (fun i => axis s q r (rot (rot (Z i))))) := by
  have cap₁ : wgt w (fun i => trimean q r s (f i) (g i) (k i)) ≤ 2 := by
    unfold trimean
    rw [av_fubini]
    exact pq.le fun a => pr.le fun b => ps.le fun c => cap a b c
  have cap₂ : wgt w (fun i => trimean r s q (g i) (k i) (f i)) ≤ 2 := by
    simp_rw [trimean_rotate q r s] at cap₁
    exact cap₁
  have cap₃ : wgt w (fun i => trimean s q r (k i) (f i) (g i)) ≤ 2 := by
    simp_rw [trimean_rotate r s q] at cap₂
    exact cap₂
  have hm : 0 < M := by omega
  refine numeric ha (Nat.cast_pos.mpr n) l u total
    (cover_total w hw pq pr ps f g k Z hz hi n hm hs)
    (axis_sum w hw pq pr ps n α f g k Z cap₁)
    (axis_sum w hw pr ps pq n α g k f (fun i => rot (Z i)) cap₂) ?_
  split
  next t =>
    subst M
    simp only [high_one ps, wgt, mul_zero, Finset.sum_const_zero, add_zero]
    positivity
  next t =>
    rw [m.resolve_left t]
    exact axis_sum w hw ps pq pr n α k f g (fun i => rot (rot (Z i))) cap₃

/-- The three-row lower bound of Note G. The positions in the averaged
square for a fixed pair in the other two rows form a fiber over that pair. -/
theorem weighted_lower_three (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pq : IsLaw q) (f g k : I → A → Fin 4)
    (Z : I → A → A → A → ℝ)
    (hz : ∀ i, 0 < w i → ∀ a b c, 0 ≤ Z i a b c)
    (hi : ∀ i, 0 < w i → ∀ a b c, Z i a b c ≤ flag (tricolor (f i a) (g i b) (k i c)))
    {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (cap : ∀ a b c, mass w (fun i => tricolor (f i a) (g i b) (k i c)) ≤ 2)
    (hs : ∀ (x y z : Fin (samples α) → A),
      mass w (fun i => allActive (sampleColors (f i) (g i) (k i) x y z)) ≤
        9*(samples α:ℝ)^2)
    (total : 63/64*α ≤ wgt w (fun i => av q q q (Z i))) :
    3*(α^3/2^16) ≤ wgt w (fun i => axis q q q (Z i)) +
      wgt w (fun i => axis q q q (rot (Z i))) +
      wgt w (fun i => axis q q q (rot (rot (Z i)))) := by
  obtain ⟨n,l,u⟩ := samples_spec ha ha1
  have result := lower w hw pq pq pq f g k Z hz hi ha
    (Nat.zero_lt_of_lt n) l u (M := samples α) (.inr rfl) cap
    (fun x y z => (hs x y z).trans_eq (by ring)) total
  rw [if_neg n.ne'] at result
  exact result

def av2 (q : A → ℝ) (z : A → A → ℝ) := wgt q (fun a => wgt q (z a))

def axis2 (q : A → ℝ) (z : A → A → ℝ) := wgt q (fun a => (wgt q (z a))^2)

theorem weighted_lower_two (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pq : IsLaw q) (f g : I → A → Fin 4) (k : I → Fin 4)
    (Z : I → A → A → ℝ)
    (hz : ∀ i, 0 < w i → ∀ a b, 0 ≤ Z i a b)
    (hi : ∀ i, 0 < w i → ∀ a b, Z i a b ≤ flag (tricolor (f i a) (g i b) (k i)))
    {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (cap : ∀ a b, mass w (fun i => tricolor (f i a) (g i b) (k i)) ≤ 2)
    (hs : ∀ (x y : Fin (samples α) → A),
      mass w (fun i => allActive (fun j : Option (Fin (samples α) ⊕ Fin (samples α)) =>
        j.elim (k i) (Sum.elim (f i ∘ x) (g i ∘ y)))) ≤ 4*(samples α:ℝ))
    (total : 63/64*α ≤ wgt w (fun i => av2 q (Z i))) :
    2*(α^3/2^16) ≤ wgt w (fun i => axis2 q (Function.swap (Z i))) +
      wgt w (fun i => axis2 q (Z i)) := by
  obtain ⟨n,l,u⟩ := samples_spec ha ha1
  let s : Unit → ℝ := fun _ => 1
  have ps : IsLaw s := ⟨fun _ => le_rfl.trans zero_le_one, by simp [s]⟩
  let Z' := fun i a b (_ : Unit) => Z i a b
  let k' := fun i (_ : Unit) => k i
  have onet (x y : Fin (samples α) → A) (z : Fin 1 → Unit) :
      mass w (fun i => allActive (sampleColors (f i) (g i) (k' i) x y z)) ≤
        9*(samples α:ℝ)*↑(1:ℕ) := by
    refine le_trans (mass_mono hw ?_) ((hs x y).trans ?_)
    · intro i H
      have lift (c : Fin 4) (hc : ∃ j, sampleColors (f i) (g i) (k' i) x y z j = c) :
          ∃ j : Option (Fin (samples α) ⊕ Fin (samples α)),
            j.elim (k i) (Sum.elim (f i ∘ x) (g i ∘ y)) = c := by
        obtain ⟨j,hj⟩ := hc
        rcases j with a|b|d
        · exact ⟨some (.inl a),hj⟩
        · exact ⟨some (.inr b),hj⟩
        · exact ⟨none,hj⟩
      exact ⟨lift _ H.1,lift _ H.2.1,lift _ H.2.2⟩
    · norm_num
      linarith [Nat.cast_nonneg (α := ℝ) (samples α)]
  have T : 63/64*α ≤ wgt w (fun i => av q q s (Z' i)) := by
    simpa only [Z',av,av2,ps.const] using total
  have result := lower w hw pq pq ps f g k' Z' (fun i hi a b _ => hz i hi a b)
    (fun i hw' a b _ => hi i hw' a b) ha (Nat.zero_lt_of_lt n) l u (M := 1) (.inl rfl)
    (fun a b _ => cap a b) onet T
  rw [if_pos rfl,add_zero] at result
  apply le_trans (b := (3:ℝ)*(α^3/2^16))
  · linarith [show 0 < α^3 by positivity]
  simpa only [axis2,axis,Z',rot,ps.const,Function.swap] using result

#print axioms weighted_lower_three
#print axioms weighted_lower_two

end ConcreteF.TriEnergy
