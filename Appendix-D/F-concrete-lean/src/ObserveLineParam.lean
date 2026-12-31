import ObserveTrial
/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy
variable {N : ℕ}
variable {T : Table Ground} {g : Posn Ground} {f : T.Point → ℝ} {δ : ℝ}
open ConcreteF.CRT.Lattice
variable {B : ℕ}

theorem line_offset (big : primeP ≤ B) (a b c : Ground) :
    ∃ t : Ground, C t ∈ opSet omegaK (E (E B)) ∧
      (∀ v ∈ sites B, placeNorm v t ≤ (E B:ℝ)⁻¹) ∧
      a+t ≠ 0 ∧ b+t ≠ 0 ∧ c+t ≠ 0 := by
  have h := big.trans (E.grows _)
  have cap : ({-a,-b,-c} : Finset Ground).card ≤ P (E B) := by
    have l := Finset.card_insert_le (-a) ({-b,-c} : Finset Ground)
    have m := Finset.card_insert_le (-b) ({-c} : Finset Ground)
    rw [Finset.card_singleton] at m
    have p := (Regular.p100 h).trans (P.grows _)
    omega
  obtain ⟨t,avoid,short,small⟩ := weak_step h le_rfl (primeP_prime.pos.trans_le h)
    (P.grows _) (sites B) (fun z hz => ((Residual.FixedField.sites_fin B _).mp hz).trans
      ((E.grows _).trans (P.grows _))) (fun _ => 0) (fun _ _ => by rw [map_zero]; exact opSet_zero _ _)
      _ cap
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at avoid
  exact ⟨t,short,fun _ hv => by simpa using (small _ hv).le,
    fun e => avoid.1 (eq_neg_of_add_eq_zero_right e),
    fun e => avoid.2.1 (eq_neg_of_add_eq_zero_right e),
    fun e => avoid.2.2 (eq_neg_of_add_eq_zero_right e)⟩

theorem line_size (big : primeP ≤ B) :
    (E B:ℝ)⁻¹ + (E B:ℝ)⁻¹*(2*scalarBound B+1) ≤ (B:ℝ)⁻¹/2 := by
  have hi := Regular.p100 big
  have u := Within.start (primeP_prime.two_le.trans big) (le_refl _)
  have two := u.weaken (by omega : 2 ≤ B)
  have one := u.weaken (by omega : 1 ≤ B)
  have le : 2*(1+(2*scalarBound B+1))*B ≤ E B :=
    ((two.mul (one.add ((two.mul (scalarWithin big le_rfl)).add one))).mul u).pay (by omega)
  have hp := primeP_prime.pos.trans_le big
  have ep := hp.trans_le (E.grows B)
  have t : (1+(2*(scalarBound B:ℝ)+1))/(E B:ℝ) ≤ 1/(2*B:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,←mul_assoc,mul_comm _ (2:ℝ)]
    exact_mod_cast le
  convert t using 1 <;> ring

#print axioms line_offset
end ConcreteF.Windows.Observe
