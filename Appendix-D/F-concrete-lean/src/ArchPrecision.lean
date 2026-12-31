import ArchCoords

/-! The observation error can be prescribed before the width, independently of the size of the future test menu. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}

def accuracy (w : ℕ) := jump 1000 (jump 1 w)
def aperture (x : ℕ) := jump 25 x
def testCap (j x : ℕ) := jump (j+1400) x

theorem level_cost (big : primeP ≤ u) (low : matchAt u ≤ w) :
    loss (jump 1 w) ≤ commonLevel u ∧ commonLevel u ≤ 1 := by
  have high := big.trans (((jump 585).grows _).trans (E.grows _))
  have a : E (starIndex u) ≤ matchAt u :=
    (E_le_jump 0 _).trans (jump_comp (by decide : 0 < 600) (by decide : 585 < 600))
  exact ⟨WordEst.inv_mono (p100 high) (a.trans (low.trans ((jump 1).grows _))),top high⟩

theorem precision (big : primeP ≤ w) (low : jump 1100 w ≤ b) :
    E (accuracy w) ≤ b ∧ 2*loss b ≤ Counts.error (accuracy w)/100 := by
  have ht : primeP ≤ accuracy w := big.trans (((jump 1).grows _).trans ((jump 1000).grows _))
  have a : accuracy w ≤ jump 1001 w := jump_comp (by decide) (by decide)
  have d := Price.budget a
  have late : P (E (accuracy w)) ≤ b := (P_le_jump 0 _).trans (((jump 0).mono d).trans
    ((jump_comp (by decide : 0 < 1100) (by decide : 1002 < 1100)).trans low))
  have grow := (Counts.order ht).1.trans (Counts.bounds ht).2.2.2
  have he := ht.trans (E.grows _)
  have hi : 200 ≤ E (accuracy w) := (by decide : 200 ≤ 10^9).trans (huge he)
  have bound : 200*loss b ≤ loss (E (accuracy w)) := by
    simpa only [Nat.cast_ofNat] using multiplied_inv he hi late
  have rate : loss (E (accuracy w)) ≤ Counts.error (accuracy w) :=
    WordEst.inv_mono (p100 (ht.trans grow)) (Counts.paid ht).2.2.1
  exact ⟨(P.grows _).trans late,by linarith only [bound,rate]⟩

theorem price (big : primeP ≤ w) (lev : loss (jump 1 w) ≤ τ) :
    6*charge (accuracy w) τ ≤ loss w := by
  have a := charge_cost (big.trans ((jump 1).grows _))
    (le_refl (accuracy w)) lev
  have b : 6*loss (jump 1 w) ≤ loss w := by
    simpa only [Nat.cast_ofNat] using multiplied_inv big
      ((by decide : 6 ≤ 100).trans (p100 big)) (P_le_jump 1 w)
  exact (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 6)).trans b

theorem window (big : primeP ≤ x) :
    2*loss (aperture x) ≤ (Pack.reach x:ℝ)⁻¹/2 := by
  have h : primeP ≤ Pack.reach x := big.trans ((jump 21).grows _)
  have price : P (Pack.reach x) ≤ aperture x :=
    (P_le_jump 0 _).trans (jump_comp (by decide : 0 < 25) (by decide : 21 < 25))
  have l : 4*loss (aperture x) ≤ loss (Pack.reach x) := by
    simpa only [Nat.cast_ofNat] using multiplied_inv h ((by decide : 4 ≤ 100).trans (p100 h)) price
  change 2*loss (aperture x) ≤ loss (Pack.reach x)/2
  linarith only [l]

#print axioms precision
end ConcreteF.Windows.Arch

