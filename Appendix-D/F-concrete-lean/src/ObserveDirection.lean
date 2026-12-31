import ObserveConjugate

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
variable {e δ : ℝ} {Y : T.Point → ℝ}

theorem direction (hq : IsLaw q) (w : A → G) (hf : FiniteVec T f)
    (hp : ∀ i, IsLaw (p i)) (x : ∀ i, C i → G) (S : Finset I)
    (spread : ∀ J ∈ S.powersetCard 3, Resolves T D q w n (∏ i ∈ J, P (p i) (x i)))
    (he : 0 ≤ e) (hd : 0 ≤ δ) (samples : 12 ≤ e * S.card)
    (powers : 36 * (S.card:ℝ)^3 ≤ e * (n+1:ℝ))
    (eq : Y = applyOp T D (P q w) f)
    (ds : ∀ a, rootNorm T (shift T (D (w a)) Y - Y) ≤ 2*δ)
    (diff : ∀ i, ∀ a b, rootNorm T (shift T (D ((x i a)⁻¹*x i b)) Y - Y) ≤ 2*δ)
    (h : Posn k) (v : I → G)
    (move : ∀ i, ∀ a b, ∃ m : Posn k, m*h = D ((x i a)⁻¹*(v i*x i b))*m ∧
      rootNorm T (shift T m f - f) ≤ δ) :
    pair T f (shift T h f) ≤ sqNorm T Y + 2*e*sqNorm T f + 14*(rootNorm T f * δ) := by
  have hy : FiniteVec T Y := eq.symm ▸ apply_finite T D _ hf
  have cap : rootNorm T Y ≤ rootNorm T f := eq.symm ▸ rootNorm_P T D hq w hf
  have c := mean_pair D hq w hf hy eq ds
  let b := pair T f (shift T h f) - sqNorm T Y - 14*(rootNorm T f * δ)
  have per (i) : b ≤ sqNorm T (applyOp T D (P (p i) (x i)) (f-Y)) := by
    have z := smooth D (hp i) (x i) hf h (v i) (move i)
    have l := energy D (hp i) (x i) hf hy hd cap c (adjoint_drift D (hp i) (x i) hy (diff i))
    unfold b
    linarith only [l,z]
  have rem := residual D hq w hf hp x S spread
  rw [←eq] at rem
  have total := (Finset.sum_le_sum (s:=S) (fun i _ => per i)).trans rem
  rw [Finset.sum_const,nsmul_eq_mul] at total
  have pos : 0 < (S.card:ℝ) := by
    by_contra! a
    linarith only [samples,mul_nonpos_of_nonneg_of_nonpos he a]
  have scale : (S.card:ℝ)^3 * (36/(n+1:ℝ)) ≤ e := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact powers
  have cost : 8 + (S.card:ℝ)^3 * (36/(n+1:ℝ)) ≤ S.card * (2*e) := by
    nlinarith only [samples,scale,mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ S.card by exact_mod_cast (show 0 < S.card by exact_mod_cast pos)) he]
  have sub := total.trans (mul_le_mul_of_nonneg_right cost (sqNorm_nn T f))
  rw [mul_assoc (S.card:ℝ)] at sub
  have low := le_of_mul_le_mul_left sub pos
  unfold b at low
  linarith only [low]

#print axioms direction
end ConcreteF.Windows.Observe
