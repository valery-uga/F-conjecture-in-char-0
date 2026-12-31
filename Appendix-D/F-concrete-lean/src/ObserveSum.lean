import ObserveLip

/-! Note P, weighted observations. Keep the factor ‖f‖ in every error
so summing over places does not cost the number of places. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 600000
variable {k : Type*} [Field k] {T : Table k} {f W X : T.Point → ℝ} {e u : ℝ}
variable {I : Type*} [Fintype I] {L : ℝ}
variable {J : Type*} [Fintype J]

theorem sum_bound {n r : J → ℝ} (nn : ∀ i, 0 ≤ n i) (rn : ∀ i, 0 ≤ r i)
    (norm : ∑ i, n i ^ 2 ≤ 1) (drift : ∑ i, r i ^ 2 ≤ e^2) (he : 0 ≤ e)
    (hl : 0 ≤ L) {m : ℕ} (count : m ≤ 12) (D : J → ℝ)
    (bound : ∀ i, D i ≤ 2*n i * (L * (m * (5*r i)) + 2*r i)) :
    ∑ i, D i ≤ 200 * (1+L) * e := by
  have cs : ∑ i, n i * r i ≤ e := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ n r).trans ?_
    have b := (Real.sqrt_le_sqrt norm).trans_eq Real.sqrt_one
    exact (mul_le_mul b ((Real.sqrt_le_sqrt drift).trans_eq (Real.sqrt_sq he))
      (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
  have cnt : (m:ℝ) ≤ 12 := by exact_mod_cast count
  refine le_trans (b:=∑ i, 200*(1+L)*(n i*r i)) (Finset.sum_le_sum fun i _ => ?_) ?_
  · refine (bound i).trans ?_
    have a := mul_le_mul_of_nonneg_right cnt (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (rn i))
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left a hl) le_rfl)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (nn i))).trans ?_
    have tmp := mul_nonneg (nn i) (rn i)
    linarith only [tmp,mul_nonneg hl tmp]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left cs (by positivity)

theorem observation {C : J → Type*} [∀ j, Fintype (C j)]
    (f : J → T.Point → ℝ) (hf : ∀ j, FiniteVec T (f j))
    (norm : ∑ j, sqNorm T (f j) ≤ 1)
    (q : ∀ j, C j → ℝ) (hq : ∀ j, IsLaw (q j))
    (s : ∀ j, C j → Posn k) (g : J → Posn k)
    (X : J → T.Point → ℝ) (hx : ∀ j x, |X j x| ≤ 1)
    (w : J → (I → ℝ) → ℝ) (hl : 0 ≤ L) (hw : ∀ j, Lip L (w j))
    (p : J → I → T.Point → ℝ) (count : Fintype.card I ≤ 12)
    (bw : ∀ j x, |weight (T:=T) (w j) (p j) x| ≤ 1)
    (r : J → ℝ) (rn : ∀ j, 0 ≤ r j) (he : 0 ≤ e) (drift : ∑ j, r j ^ 2 ≤ e^2)
    (stable : ∀ j h, h = g j ∨ (∃ a, h = s j a) →
      rootNorm T (shift T h (f j) - f j) ≤ r j ∧
      ∀ i, rootNorm T (f j * (shift T h (p j i) - p j i)) ≤ 5*r j) :
    ∑ j, |read T (f j) (weight (T:=T) (w j) (p j)) (shift T (g j) (X j)) -
      read T (f j) (weight (T:=T) (w j) (p j)) (avgShift T (q j) (s j) (X j))| ≤
      200*(1+L)*e := by
  refine sum_bound (fun j => rootNorm_nn T (f j)) rn (by simpa only [rootNorm_sq] using norm)
    drift he hl count _ ?_
  intro j
  have b := stable j (g j) (Or.inl rfl)
  have a := fun i => stable j (s j i) (Or.inr ⟨i,rfl⟩)
  exact compare (hf j) (bw j) (hx j) (hq j) (s j) (fun i => (a i).1)
    (fun i => weight_change (hf j) hl (hw j) _ (a i).2) (g j) b.1
      (weight_change (hf j) hl (hw j) _ b.2)

#print axioms observation
end ConcreteF.Windows.Observe
