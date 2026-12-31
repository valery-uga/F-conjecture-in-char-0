import ArchSecond

/-! Pay for every test of the activity estimate at the second width. -/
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

def ball (T : Table Ground) (r w : ℕ) (i : T.Active) :=
  Dom.ActiveBall (T.colors i) (shiftQ r) (gridDepth w) (meshDenom w) (far r)

theorem grid_time (hw : primeP ≤ w) :
    gridCap (gridDepth w+1) + 7 ≤ testCap 300000 w ∧ gridDepth w+10 ≤ timeTwo w := by
  have a : gridDepth w + 1 ≤ jump 130001 w :=
    cushion hw (by decide : 130000 < 130001) le_rfl (by decide)
  have b : gridCap (gridDepth w+1) ≤ jump 130002 w :=
    ((jump 10).mono a).trans (jump_comp (by decide) (by decide))
  exact ⟨cushion hw (by decide : 130002 < 300000+1400) b (by decide),
    cushion hw (by decide : 130000 < 301415) le_rfl (by decide)⟩

theorem grid_size (big : primeP ≤ w) (mw : M ≤ w) :
    ((M:ℚ)+4)*radius (meshDenom w) ≤ radius (aperture w) := by
  have h : primeP ≤ aperture w := big.trans ((jump 25).grows _)
  have hi := p100 h
  have wa : w ≤ aperture w := (jump 25).grows _
  have price : E (aperture w) ≤ meshDenom w :=
    (E_le_jump 0 _).trans (jump_comp (by decide : 0 < 30) (by decide : 25 < 30))
  have a := Within.start (primeP_prime.two_le.trans h) (le_refl (aperture w))
  have b := ((a.weaken (mw.trans wa)).add (a.weaken (by omega : 4 ≤ aperture w))).mul a
  have lim : (M+4)*aperture w ≤ meshDenom w := (b.pay (by omega)).trans price
  have ap := primeP_prime.pos.trans_le h
  have lp := ap.trans_le ((E.grows _).trans price)
  unfold radius
  field_simp
  exact_mod_cast lim

theorem active_cost (core : Core T) (hx : primeP ≤ x) (xr : seed x ≤ r)
    (low : budgetTwo r ≤ w) (room : timeTwo w ≤ actionDepth)
    (a : Second T r w)
    (h : Quiet T (a.good ν) (shiftQ r) (aperture w) (testCap 300000 w) (loss (accuracyTwo r))) :
    mass T.wt (fun i => a.good ν i ∧ ¬ball T r w i) ≤ loss (seed x) := by
  have hs : primeP ≤ seed x := hx.trans ((jump 40).grows _)
  have hr := hs.trans xr
  have hw := hr.trans (((jump 1300).grows _).trans low)
  have mw : far r ≤ w := (jump_order (by decide : 32 ≤ 1300) _).trans low
  have wd : w ≤ gridDepth w := (jump 130000).grows _
  have ld : meshDenom w ≤ gridDepth w := jump_order (by decide : 30 ≤ 130000) _
  have lp := primeP_prime.pos.trans_le (hw.trans ((jump 30).grows _))
  have s := (shift_at hr).mono ((jump_order (by decide : 40 ≤ 1300) _).trans (low.trans wd))
  have cap := (grid_time hw).1
  have t : testCap 300000 w ≤ timeTwo w := jump_order (by decide : 301400 ≤ 301415) _
  have price : E (far r) ≤ accuracyTwo r :=
    (E_le_jump 0 _).trans (jump_comp (by decide : 0 < 700) (by decide : 32 < 700))
  have fee := grid_fee hs (xr.trans ((jump 32).grows _)) price
  exact (Dom.activity core (hw.trans wd) lp ld (mw.trans wd) s (grid_size hw mw)
    ((Nat.le_add_right _ 7).trans cap) (cap.trans (t.trans room)) h
    (fun i e => eligible_colors i e.1)).trans fee

#print axioms active_cost
end ConcreteF.Windows.Arch.Assembly

