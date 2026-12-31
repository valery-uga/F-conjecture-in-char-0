import ArchFees

/-! Concrete clocks for the three horizontal calls and for all subsequent tests. -/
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
namespace ConcreteF.Windows.Arch.Assembly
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
variable {J : ℕ}

variable {Y : ℕ} {o : Initial.Offer T x} {ι : Fin 2}

def accuracyOne (b : ℕ) := jump 20 b
def budgetOne (b : ℕ) := jump 1200 b
def timeOne (r : ℕ) := jump 501415 r
def denom (r : ℕ) := jump 30 r
def far (r : ℕ) := jump 32 r
def translatedAt (r : ℕ) := jump 40 r
def accuracyTwo (r : ℕ) := jump 700 r
def budgetTwo (r : ℕ) := jump 1300 r
def timeTwo (r : ℕ) := jump 301415 r
def meshDenom (r : ℕ) := jump 30 r
def intervals (r : ℕ) := jump 40 r
def recordDepth (r : ℕ) := jump 100 r
def gridDepth (r : ℕ) := jump 130000 r
def budgetThree (r : ℕ) := jump 2000 r
def timeThree (r : ℕ) := jump 101415 r

theorem cushion {i k : ℕ} (big : primeP ≤ x) (ik : i < k) (le : d ≤ jump i x)
    {m : ℕ} (small : m ≤ 100) : d+m ≤ jump k x := by
  have h := p100 (big.trans ((jump i).grows _))
  have a := Nat.mul_le_mul_left (10*jump i x) h
  exact (show _ ≤ 10*jump i x*jump i x by omega).trans
    ((WordEst.extra h).trans ((P_le_jump i _).trans (jump_comp ik ik)))

theorem first_clock (b : ℕ) : jump (500000+1416) (budgetOne b) ≤ jump 620000 b :=
  jump_comp (by decide) (by decide : 1200 < 620000)

theorem second_clock (b : ℕ) : jump (300000+1416) (budgetTwo b) ≤ timeOne b :=
  jump_comp (by decide) (by decide : 1300 < 501415)

theorem third_clock (b : ℕ) : jump (100000+1416) (budgetThree b) ≤ gridDepth b :=
  jump_comp (by decide) (by decide : 2000 < 130000)

theorem first_data (big : primeP ≤ r) (le : b ≤ r) :
    Start (aperture r) (candidateSize b) (denom r) (far r) := by
  have a : primeP ≤ aperture r := big.trans ((jump 25).grows _)
  have h := p100 a
  have e : E (aperture r) ≤ denom r :=
    (E_le_jump 0 _).trans (jump_comp (by decide : 0 < 30) (by decide : 25 < 30))
  have sm : candidateSize b ≤ aperture r := jump_le (by decide : 10 ≤ 25) le
  have df : denom r ≤ far r := jump_order (by decide : 30 ≤ 32) _
  have z := Within.start (primeP_prime.two_le.trans a) (le_refl (aperture r))
  have one := z.weaken (by omega : 1 ≤ aperture r)
  have p := (((z.weaken (by omega : 4 ≤ aperture r)).mul ((z.weaken sm).add one)).mul z).add one
  exact ⟨a,sm,(width_cost a).2.1.trans e,df,(p.pay (by omega)).trans (e.trans df)⟩

theorem early_call (hx : Outer x) (o : Initial.Offer T x) (live : Initial.Live o) (l : Fin 2) :
    seed x ≤ o.w l ∧ matchAt (seed x) ≤ accuracyOne (o.w l) ∧
    jump 1011 (seed x) ≤ budgetOne (o.w l) ∧
    jump 1100 (accuracyOne (o.w l)) ≤ budgetOne (o.w l) ∧
    x+17 ≤ budgetOne (o.w l) := by
  have le := live.1.trans ((E.grows _).trans (o.earlier l))
  have q : seed x ≤ o.w l := (jump_order (by decide : 40 ≤ 10000) _).trans le
  have t : matchAt (seed x) ≤ o.w l :=
    (jump_comp (by decide : 600 < 10000) (by decide : 40 < 10000)).trans le
  exact ⟨q,t.trans ((jump 20).grows _),jump_le (by decide) q,
    jump_comp (by decide) (by decide : 20 < 1200),
    (cushion hx.large (by decide : 0 < 10000) ((jump 0).grows _) (by decide : 17 ≤ 100)).trans
      (le.trans ((jump 1200).grows _))⟩

#print axioms early_call
end ConcreteF.Windows.Arch.Assembly

