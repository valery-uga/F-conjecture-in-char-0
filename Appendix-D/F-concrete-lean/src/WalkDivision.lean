import WalkSegment

/-! A factorial multiple makes both positive returns compatible with one integral subdivision. -/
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
namespace ConcreteF.Windows.Arch.Walk
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}
variable {a e z h s₀ : ℚ}
open NumberField ConcreteF.CRT ConcreteF.Windows.Arch.Dom
variable {D L M N : ℕ} {i : ℤ}

open scoped BigOperators
variable {k : ℚ} {z₀ : Pair} {m' : ℕ}

variable {f g : ℚ} {χ : R → Fin 4} {Z : Finset ℚ}
variable {l S : ℕ}
open Mesh
open RationalSections.LabelHeight (runs lin sub_const)
open ConcreteF.SecondChart (sec timesX)
variable {c₀ c₁ : ℚ} {U V : Dom.Pair}
open JointWindow (Across)

def divider (w : ℕ) := jump 20 w
def multiple (m w : ℕ) := m.factorial*m.factorial*divider w
def ceiling (w : ℕ) := jump 30 w

theorem divider_pos (big : primeP ≤ w) : 0 < divider w :=
  primeP_prime.pos.trans_le (big.trans ((jump 20).grows _))

theorem div_mul (m w : ℕ) : divider w ≤ multiple m w :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

theorem sub_price (big : primeP ≤ w) (mw : M ≤ w) :
    multiple M w*(divider w+M) ≤ ceiling w ∧ multiple M w ≤ ceiling w := by
  have hi : primeP ≤ divider w := big.trans ((jump 20).grows _)
  have e := p100 hi
  have cap : E (divider w) ≤ ceiling w :=
    (E_le_jump 0 _).trans (jump_comp (by decide : 0 < 30) (by decide : 20 < 30))
  have l := Within.start (primeP_prime.two_le.trans hi) (le_refl (divider w))
  have m := l.weaken (mw.trans ((jump 20).grows _))
  have a := (m.factorial.mul m.factorial).mul l
  exact ⟨((a.mul (l.add m)).pay (by omega)).trans cap,(a.pay (by omega)).trans cap⟩

theorem synchronized (big : primeP ≤ w) (mw : M ≤ w)
    {i j : ℕ} (ip : 0 < i) (im : i < M) (jp : 0 < j) (jm : j < M) :
    ∃ N : ℕ, 0 < N ∧ N ≤ ceiling w ∧
    (1-(i:ℚ)*(-radius (divider w)))/(N:ℚ) +
      ((i:ℚ)*(-radius (divider w)))*((j:ℚ)*radius (multiple M w)) = 0 := by
  let A := divider w
  let B := multiple M w
  have ap : 0 < A := divider_pos big
  have bp : 0 < B := ap.trans_le (div_mul _ _)
  have cut : i*j ∣ B*(A+i) := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (mul_dvd_mul (Nat.dvd_factorial ip im.le) (Nat.dvd_factorial jp jm.le)) _) _
  let N := B*(A+i)/(i*j)
  have np : 0 < N := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos bp (by omega)) cut) (Nat.mul_pos ip jp)
  have lim : N ≤ ceiling w :=
    (Nat.div_le_self _ _).trans ((Nat.mul_le_mul_left B (Nat.add_le_add_left im.le A)).trans
      (sub_price big mw).1)
  refine ⟨N,np,lim,?_⟩
  have eq : (i:ℚ)*j*N = (B:ℚ)*(A+i) := by exact_mod_cast Nat.mul_div_cancel' cut
  change (1-(i:ℚ)*(-radius A))/(N:ℚ) + ((i:ℚ)*(-radius A))*((j:ℚ)*radius B) = 0
  unfold radius
  field_simp
  linarith only [eq]

theorem frac_bounds (hn : 0 < N) (le : j ≤ N) :
    0 ≤ fraction j N ∧ fraction j N ≤ 1 := by
  unfold fraction
  exact ⟨by positivity,div_le_one_of_le₀ (Nat.cast_le.mpr le) (by positivity)⟩

#print axioms synchronized
end ConcreteF.Windows.Arch.Walk

