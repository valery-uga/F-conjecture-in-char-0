import ObserveProduct

/-! A half-step of an average controls the mean squared displacement. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k G A : Type*} [Field k] [CommGroup G] [Fintype A] {T : Table k}
    (D : G →* Posn k) {q : A → ℝ} {f : T.Point → ℝ}
variable {I : Type*} {C : I → Type*} [∀ i, Fintype (C i)]
    {p : ∀ i, C i → ℝ} {n : ℕ}

theorem residual (hq : IsLaw q) (w : A → G) (hf : FiniteVec T f)
    (hp : ∀ i, IsLaw (p i)) (x : ∀ i, C i → G) (S : Finset I)
    (spread : ∀ J ∈ S.powersetCard 3, Resolves T D q w n (∏ i ∈ J, P (p i) (x i))) :
    ∑ i ∈ S, sqNorm T (applyOp T D (P (p i) (x i)) (f - applyOp T D (P q w) f)) ≤
      (8 + (S.card:ℝ)^3 * (36/(n+1:ℝ))) * sqNorm T f := by
  let y := applyOp T D (P q w) f
  have hy : FiniteVec T y := apply_finite T D _ hf
  have cap : sqNorm T (f-y) ≤ 4 * sqNorm T f := by
    have le := (rootNorm_sub_le T hf hy).trans
      (add_le_add (le_refl _) (rootNorm_P T D hq w hf))
    have b := pow_le_pow_left₀ (rootNorm_nn _ _) le 2
    rw [←rootNorm_sq,←rootNorm_sq]
    linarith only [b]
  have h := count_bound (fun i => good_R T D (p i) (x i))
    (fun i => good_not_R T D (hp i) (x i)) S (hf.sub hy)
    (mul_nonneg (by positivity : (0:ℝ) ≤ 36/(n+1:ℝ)) (sqNorm_nn T f))
    (fun J hj => (product_form D p x J (hf.sub hy)).trans_le ((spread J hj).bound hq hf))
  have eq (i) : form T D (R (p i) (x i)) (f-y) =
      sqNorm T (applyOp T D (P (p i) (x i)) (f-y)) := by
    rw [form,pair_R T D _ _ (hf.sub hy) (hf.sub hy),pair_self]
  simp only [eq] at h
  change ∑ i ∈ S, sqNorm T (applyOp T D (P (p i) (x i)) (f-y)) ≤ _
  linarith only [h,cap]

#print axioms residual
end ConcreteF.Windows.Observe
