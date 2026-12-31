import ObserveFamily

/-! The empirical second moment in Note P, allowing arbitrary finite laws. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 650000
variable {k : Type*} [Field k] {T : Table k} {I A : Type*} [Fintype I] [Fintype A]

theorem sample {C : I → Type*} [∀ i, Fintype (C i)]
    {d e : ℝ} {m : A → ℝ} (hm : IsLaw m) (small : ∀ a, m a ≤ d) (hd : 0 ≤ d)
    (he : 0 ≤ e) (one : e ≤ 1) {r : I → ℝ} (err : ∑ i, r i ^ 2 ≤ e^2)
    (q : ∀ i, C i → ℝ) (hq : ∀ i, IsLaw (q i)) (s : ∀ i, C i → Posn k)
    (g : A → I → Posn k)
    (f X : I → T.Point → ℝ) (hf : ∀ i, FiniteVec T (f i))
    (norm : ∑ i, sqNorm T (f i) ≤ 1) (hx : ∀ i x, |X i x| ≤ 1)
    (ds : ∀ i a, rootNorm T (shift T (s i a) (f i) - f i) ≤ r i)
    (dg : ∀ i a, rootNorm T (shift T (g a i) (f i) - f i) ≤ r i) :
    let ξ := fun i => f i * X i
    let Y := fun i => avgShift T (q i) (s i) (ξ i)
    let V := fun a i => shift T (g a i) (ξ i)
    (∀ i a, rootNorm T (shift T (s i a) (Y i) - Y i) ≤ 2*r i) →
    (∀ i a, rootNorm T (shift T (g a i) (Y i) - Y i) ≤ 2*r i) →
    (∀ a b, a ≠ b → familyPair T (fun _ => 1) (V a) (V b) ≤
      familySq T (fun _ => 1) Y + 16*e) →
    familyNorm T (fun _ => 1) ((fun i => f i * avgShift T m (fun a => g a i) (X i)) -
      (fun i => f i * avgShift T (q i) (s i) (X i))) ≤ Real.sqrt d + 7 * Real.sqrt e := by
  intro ξ Y V ys yg corr
  have hξ (i) : FiniteVec T (ξ i) := (hf i).mul_right _
  have unit : ∑ i, sqNorm T (ξ i) ≤ 1 := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans norm
    rw [←rootNorm_sq,←rootNorm_sq]
    exact pow_le_pow_left₀ (rootNorm_nn _ _) (rootNorm_mul_bound T (hf i) (hx i)) 2
  have hv (a i) : FiniteVec T (V a i) := (hξ i).shift _
  have hy (i) : FiniteVec T (Y i) := finiteVec_avgShift T _ _ (hξ i)
  have low := fun a => fam_cross q hq s hξ unit he err (Y:=Y) (fun _ => rfl) ys (g a) (fun i => yg i a)
  refine deviation (fun _ => zero_le_one) hm small hd he one hv hy ?_ corr low
    (fun i => (hf i).mul_right _) (fun i => (hf i).mul_right _) ?_ ?_
  · intro a
    simpa only [familySq,wgt,one_mul,V,sqNorm_shift] using unit
  · rw [familyNorm_sub_comm]
    exact fam_close he err fun i => profile_near T hm (fun a => g a i) (hf i) (X i) (hx i) (dg i)
  exact fam_close he err fun i => profile_near T (hq i) (s i) (hf i) (X i) (hx i) (ds i)

#print axioms sample
end ConcreteF.Windows.Observe
