import FRMomHit
import FRAvg

/-!
# Weighted moments from deterministic tests on lists

The constants below are independent of the number of colorings and of the
size of the sampled ring. No hypothesis on the total weight is needed.
-/

open scoped BigOperators Classical
noncomputable section
namespace ConcreteF.Final

variable {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)

section Sampling
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C]

def hit {U : Type*} (P : U → Prop) {N : ℕ} (f : Fin N → U) :=
  ∃ j, P (f j)

private theorem about_scaled (r s t x y z n : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hn : 0 ≤ n)
    (a : n * r / 2 ≤ x) (b : n * s / 2 ≤ y) (c : n * t / 2 ≤ z) :
    r * s * t * n ^ 3 ≤ 8 * (x * y * z) := by
  have hx : 0 ≤ x := le_trans (by positivity) a
  have hy : 0 ≤ y := le_trans (by positivity) b
  calc
    _ = 8 * (n*r/2 * (n*s/2) * (n*t/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul a b (by positivity) hx) c (by positivity) (by positivity))
      (by norm_num)

include hw in
theorem mom_three_samples (P : I → A → Prop) (Q : I → B → Prop) (T : I → C → Prop)
    {N : ℕ} (n : 0 < N) {d c : ℝ} (hd : d ≤ 1 / (N : ℝ))
    (h : ∀ (x : Fin N → A) (y : Fin N → B) (z : Fin N → C),
      mass w (fun i => hit (P i) x ∧ hit (Q i) y ∧ hit (T i) z) ≤ c) :
    wgt w (fun i => flag (prob (P i) ≤ d ∧ prob (Q i) ≤ d ∧ prob (T i) ≤ d) *
      (prob (P i) * prob (Q i) * prob (T i))) ≤ 8*c / (N : ℝ)^3 := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ)^3), ← wgt_mul]
  have W := mom_product_bound w (fun i => hit (P i) (N := N))
    (fun i => hit (Q i) (N := N)) (fun i => hit (T i) (N := N)) h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left W (by norm_num : (0:ℝ) ≤ 8))
  rw [← mul_wgt]
  apply wgt_mono hw
  intro i
  by_cases ok : prob (P i) ≤ d ∧ prob (Q i) ≤ d ∧ prob (T i) ≤ d
  · rw [flag_true ok, one_mul]
    exact about_scaled _ _ _ _ _ _ _ (prob_nn _) (prob_nn _) (prob_nn _) (Nat.cast_nonneg _)
      (mom_hit _ n (ok.1.trans hd)) (mom_hit _ n (ok.2.1.trans hd))
      (mom_hit _ n (ok.2.2.trans hd))
  rw [flag_false ok, zero_mul, zero_mul]
  exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (prob_nn _) (prob_nn _)) (prob_nn _))

include hw in
theorem mom_two_samples (P : I → A → Prop) (Q : I → B → Prop) (T : I → C → Prop)
    {M : ℕ} (n : 0 < M) {θ c : ℝ} (hd : θ ≤ 1 / (M : ℝ))
    (h : ∀ (x : Fin M → A) (y : Fin M → B) (z : C),
      mass w (fun i => hit (P i) x ∧ hit (Q i) y ∧ T i z) ≤ c) :
    wgt w (fun i => flag (prob (P i) ≤ θ ∧ prob (Q i) ≤ θ) *
      prob (P i) * prob (Q i) * prob (T i)) ≤ 4*c / (M : ℝ)^2 := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ)^2), ← wgt_mul]
  have W := mom_product_bound w (fun i => hit (P i) (N := M))
    (fun i => hit (Q i) (N := M)) T h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left W (by norm_num : (0:ℝ) ≤ 4))
  rw [← mul_wgt]
  apply wgt_mono hw
  intro i
  by_cases ok : prob (P i) ≤ θ ∧ prob (Q i) ≤ θ
  · rw [flag_true ok, one_mul]
    have a := mom_hit _ n (ok.1.trans hd)
    have b := mom_hit _ n (ok.2.trans hd)
    have c' := mul_le_mul a b
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (prob_nn _)) (by norm_num))
      (prob_nn _)
    calc
      _ = 4 * (((M : ℝ) * prob (P i) / 2) * ((M : ℝ)*prob (Q i) / 2) *
        prob (T i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c' (prob_nn _))
        (by norm_num)
  rw [flag_false ok, zero_mul, zero_mul, zero_mul, zero_mul]
  exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (prob_nn _) (prob_nn _)) (prob_nn _))

end Sampling

section Geometry
variable {R : Type*} [CommRing R] [Fintype R] (χ : I → Coloring R)

include hw in
/-- Note T, §5 (3). -/
theorem mom_small {N : ℕ} (hN : 0 < N) {d Tn : ℝ} (hd : d ≤ 1 / (N : ℝ))
    (h : ∀ f : Fin (3*N) → Pt R, mass w (fun i => allActive (χ i ∘ f)) ≤ Tn) :
    wgt w (fun i => flag (area (χ i) 1 ≤ d ∧ area (χ i) 2 ≤ d ∧ area (χ i) 3 ≤ d) *
      (area (χ i) 1 * area (χ i) 2 * area (χ i) 3)) ≤ 8*Tn / (N : ℝ)^3 := by
  apply mom_three_samples w hw (fun i x => χ i x = 1) (fun i y => χ i y = 2)
    (fun i z => χ i z = 3) hN hd
  intro x y z
  let e : (Fin N ⊕ Fin N ⊕ Fin N) ≃ Fin (3*N) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_sum]; simp; omega)
  let f : Fin (3*N) → Pt R := (Sum.elim x (Sum.elim y z)) ∘ e.symm
  refine le_trans (mass_mono hw ?_) (h f)
  rintro i ⟨⟨a,ha⟩,⟨b,hb⟩,⟨l,hl⟩⟩
  exact ⟨⟨e (Sum.inl a),by simpa [f] using ha⟩,
         ⟨e (Sum.inr (Sum.inl b)),by simpa [f] using hb⟩,
         ⟨e (Sum.inr (Sum.inr l)),by simpa [f] using hl⟩⟩

include hw in
/-- Note T, §5 (4). A 2M-term list on the line and one more point. -/
theorem mom_line (x u : Pt R) {M : ℕ} (hM : 0 < M) {θ Tl : ℝ}
    (hθ : θ ≤ 1 / (M : ℝ))
    (h : ∀ (s : Fin (2*M) → R) (z : Pt R),
      mass w (fun i => allActive (fun j : Option (Fin (2*M)) =>
        χ i (j.elim z (fun l => linePt x u (s l))))) ≤ Tl) :
    wgt w (fun i => flag (share (χ i) x u 1 ≤ θ ∧ share (χ i) x u 2 ≤ θ) *
      share (χ i) x u 1 * share (χ i) x u 2 * area (χ i) 3) ≤ 4*Tl / (M : ℝ)^2 := by
  apply mom_two_samples w hw (fun i s => χ i (linePt x u s) = 1)
    (fun i s => χ i (linePt x u s) = 2) (fun i z => χ i z = 3) hM hθ
  intro a b z
  let e : (Fin M ⊕ Fin M) ≃ Fin (2*M) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum]; simp; omega)
  let s : Fin (2*M) → R := (Sum.elim a b) ∘ e.symm
  refine le_trans (mass_mono hw ?_) (h s z)
  rintro i ⟨⟨j,hj⟩,⟨l,hl⟩,hz⟩
  exact ⟨⟨some (e (Sum.inl j)),by simpa [s] using hj⟩,
         ⟨some (e (Sum.inr l)),by simpa [s] using hl⟩, ⟨none,hz⟩⟩

end Geometry

#print axioms mom_three_samples
#print axioms mom_two_samples
#print axioms mom_small
#print axioms mom_line
end ConcreteF.Final
