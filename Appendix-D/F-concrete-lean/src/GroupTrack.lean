import GroupQuadratic

/-! Simultaneous lower bounds on a fixed assignment. Any failed
incidence is charged once, including when several predicates overlap. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Signed (atCore clipSize level)
open ConcreteF.TriEnergy.Residual.FixedField (million)
open ConcreteF.LinearChild (loss pos)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def Tracks {I : Type} (T : Table Ground) (A : I → T.Active → Prop)
    (f : I → T.Point → ℝ) (τ α : ℝ) :=
  mass T.wt (fun u => ∃ i, A i u ∧ atCore T (f i) u < τ) ≤ α

variable {T : Table Ground} {I : Type} {A B : I → T.Active → Prop}
    {f g h : I → T.Point → ℝ} {τ μ α β δ : ℝ} {t : ℕ}

theorem Tracks.weaken (a : Tracks T A f τ α) (inc : ∀ i u, B i u → A i u)
    (lo : μ ≤ τ) (fee : α ≤ β) : Tracks T B f μ β := by
  refine (mass_mono T.wt_nn ?_).trans (a.trans fee)
  rintro u ⟨i,b,l⟩
  exact ⟨i,inc i u b,l.trans_le lo⟩

theorem Tracks.join [Fintype I] (a : Tracks T A f τ α) (b : Tracks T A g τ β)
    (e : ∑ i, mass T.wt (clipEvent T (f i) (g i) (h i) τ (clipSize τ δ)) ≤ δ/16) :
    Tracks T A h (Signed.beta τ δ) (α+β+δ/16) := by
  let bad := fun i => clipEvent T (f i) (g i) (h i) τ (clipSize τ δ)
  have c := (mass_exists_le T.wt T.wt_nn bad).trans e
  refine (mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn (mass_or T.wt_nn a b) c)
  rintro u ⟨i,hi,low⟩
  by_cases x : τ ≤ atCore T (f i) u
  · by_cases y : τ ≤ atCore T (g i) u
    · exact .inr ⟨i,x,y,low⟩
    exact .inl (.inr ⟨i,hi,lt_of_not_ge y⟩)
  exact .inl (.inl ⟨i,hi,lt_of_not_ge x⟩)

theorem beta_price (big : primeP ≤ t) (ht : loss t ≤ τ) (hd : loss t ≤ δ) :
    loss (E t) ≤ Signed.beta τ δ := by
  have hp := primeP_prime.pos.trans_le big
  have p := (pos big).trans_le ht
  have low := Signed.level_lower (million big) ht hd
  have paid : loss (E t) ≤ ((t:ℝ)^6)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact_mod_cast (Row.Sc.pow_le_P (Regular.p100 big) (by decide : 6 ≤ 125)).trans (Budget.ground_le_E _)
  have z := (pos (big.trans (E.grows _))).trans_le (paid.trans low)
  unfold level at low z
  linarith only [low,z,paid]

#print axioms Tracks.join
end ConcreteF.Windows.Observe
