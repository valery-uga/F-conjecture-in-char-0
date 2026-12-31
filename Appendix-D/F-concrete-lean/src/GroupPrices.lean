import GroupDrift

/-! Conjugation of the polynomial translation group. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.LabelHeight (sub sub_const sub_var)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
variable {K : ExplicitCurve.Size}
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.JointWindow (Layers)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (clipSize)
open LinearChild (loss)
open ExplicitCurve (E)
variable {I : Type} {Y : I → Finset (Posn Ground)} {D : I → AllPlaces Ground}
variable {d : ℕ} {R : Ground → Posn Ground}
open ConcreteF.SecondChart
open ConcreteF.TwoCenter (dilation dilation_apply)
open Regular (parentRow)
open RationalSections.LabelHeight (sub_comp)
variable {y z : Pt Ground} {v : AllPlaces Ground} {ρ : ℝ} {g : Posn Ground}
variable {ε M : ℝ} {n : ℕ}
open ConcreteF.CRT
variable {r j : ℕ}

theorem normal_price (big : primeP ≤ r) :
    2*(E (E r):ℝ)⁻¹*scalarBound r ≤ 1 ∧
    (E (E (E r)):ℝ)⁻¹ * (3+3*scalarBound r) ≤ (E (E r):ℝ)⁻¹ := by
  have u := Within.start (primeP_prime.two_le.trans big) (le_refl _)
  have hi := Regular.p100 big
  have a : 2*scalarBound r ≤ E r :=
    ((u.weaken (primeP_prime.two_le.trans big)).mul (scalarWithin big le_rfl)).pay (by omega)
  have up := (E.grows r).trans (E.grows _)
  have p := (primeP_prime.pos.trans_le big).trans_le up
  have pp := p.trans_le (E.grows _)
  have q := Within.start (primeP_prime.two_le.trans (big.trans up)) (le_refl _)
  have three := q.weaken (by omega : 3 ≤ E (E r))
  have b : (3+3*scalarBound r)*E (E r) ≤ E (E (E r)) :=
    ((three.add (three.mul (scalarWithin big up))).mul q).pay (by omega)
  constructor
  · rw [mul_right_comm,←div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast a.trans (E.grows _)
  rw [←div_eq_inv_mul,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast b

theorem join_price (big : primeP ≤ r) :
    let b := E (E r)
    let d := rise K j (E b)
    d+d+22 ≤ rise K (j+3) b ∧ rise K (j+3) b+3 ≤ rise K (j+4) b ∧
      rise K (j+4) b ≤ rise K (j+9) r := by
  intro b d
  have hb : primeP ≤ b := big.trans ((E.grows _).trans (E.grows _))
  have step : d ≤ rise K (j+2) b :=
    ((rise K j).mono (E_le_jump 0 _)).trans (rise_after K (by omega) (by omega))
  have hi := (Regular.p100 hb).trans ((rise K (j+2)).grows _)
  have a := Within.start (show 2 ≤ rise K (j+2) b by omega) step
  have u := Within.start (show 2 ≤ rise K (j+2) b by omega) (le_refl _)
  have first : d+d+22 ≤ E (rise K (j+2) b) :=
    ((a.add a).add (u.weaken (by omega : 22 ≤ rise K (j+2) b))).pay (by omega)
  have sec := (width_cost (hb.trans ((rise K (j+3)).grows _))).2.2
  exact ⟨first.trans (rise_round K le_rfl),
    (Nat.add_le_add le_rfl (by decide : 3 ≤ 4)).trans (sec.trans (rise_round K le_rfl)),
    ((rise K (j+4)).mono (Price.budget (E_le_jump 0 _))).trans (rise_after K (by omega) (by omega))⟩

#print axioms join_price
end ConcreteF.Windows.Observe
