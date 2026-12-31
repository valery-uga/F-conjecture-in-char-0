import GroupCharge

/-! A bounded witness for the full quadratic group supplies both its
quadratic chart and the linear restriction used in the starred case. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Counts (cutoffDepth)

variable {T : Table Ground} {J : Type} [Fintype J] {t x j0 : ℕ}
open RatFunc (X C)
open ConcreteF.SecondChart
open Horizontal
open Regular
open LinearChild (loss pos Menu active)
open RationalSections.Localization (PrimeOf)
open ConcreteF.TriEnergy.Positive (pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
variable {s w p r k b n : ℕ} {π : J → PrimeOf Ground} {A : J → T.Active → Prop}
variable {i j : ℕ} {m : Menu p} {g : LinearChild.good m}

def atTest (j r : ℕ) := jump (j+1400) r

structure Joint (T : Table Ground) (p r j : ℕ) (m : Menu p) (g : LinearChild.good m) where
  s : ℕ
  w : ℕ
  t : ℕ
  x : ℕ
  rs : r ≤ s
  sx : s ≤ x
  high : x ≤ jump (j+1300) r
  qw : fine p ≤ w
  wt : jump 1000 w ≤ t
  tx : E t ≤ x
  τ : ℝ
  level : loss w ≤ τ
  one : τ ≤ 1
  group : GroupPack T t x (j+1410) s (Colors.face m g)
  miss : mass T.wt (missed T m group τ) ≤ loss (fine p)

def GroupEstimate (T : Table Ground) : Prop :=
  ∀ {p r : ℕ}, primeP ≤ p → jump 1000 p ≤ r → ∀ j : ℕ,
    jump (j+2500) r ≤ actionDepth → ∀ (m : Menu p) (g : LinearChild.good m),
      Nonempty (Joint T p r j m g)

theorem time_bounds (big : primeP ≤ r) (rx : r ≤ x) (high : x ≤ jump (j+1300) r) :
    2*Pack.reach x ≤ atTest j r ∧ jump j (atTest j r)+1 ≤ jump (j+1410) x ∧
    jump 24 (jump (j+1410) x) ≤ jump (j+2500) r ∧
    jump (5+1110) x ≤ jump (j+2500) r := by
  have hi := big.trans (rx.trans ((jump 21).grows _))
  have up := ((jump 21).mono high).trans
    (jump_comp (by omega : 21 < j+1390) (by omega))
  have early := (width_cost hi).2.1.trans ((E.mono up).trans
    ((Price.budget (le_refl (jump (j+1390) r))).trans (jump_order (by omega : j+1390+1 ≤ j+1400) _)))
  have low := big.trans (((jump (j+1400)).grows _).trans ((jump j).grows _))
  have dep : jump j (atTest j r) ≤ jump (j+1401) x :=
    (jump_comp (by omega : j < j+1401) (by omega : j+1400 < j+1401)).trans
      ((jump (j+1401)).mono rx)
  have late := (width_cost low).2.2.trans ((E.mono dep).trans
    ((Price.budget (le_refl (jump (j+1401) x))).trans (jump_order (by omega : j+1401+1 ≤ j+1410) _)))
  have fourth := ((jump (5+1110)).mono high).trans (jump_comp (by omega : 5+1110 < j+2500) (by omega))
  have inner := ((jump (j+1410)).mono high).trans (jump_comp (by omega : j+1410 < j+1411) (by omega))
  exact ⟨early,(Nat.add_le_add le_rfl (by decide : 1 ≤ 4)).trans late,
    ((jump 24).mono inner).trans (jump_comp (by omega) (by omega)),fourth⟩

#print axioms time_bounds
end ConcreteF.Windows.Observe
