import ArchFirst

/-! A mesh determined only after the second observation width is available. -/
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

theorem shift_short (r : ℕ) : Short (denom r+1) (shiftQ r) := (Short.nat le_rfl).inv

theorem mesh_data (hr : primeP ≤ r) (br : b ≤ r) (low : budgetTwo r ≤ w)
    (sz : ListBound Z (candidateSize b)) :
    Mesh.Data (shiftQ r) (far r) (meshDenom w) (intervals w) (intervals w) Z ∧
    Z.card ≤ intervals w ∧ far r ≤ w ∧ r ≤ w := by
  have start := first_data hr br
  have hs := start.hugeS
  have h : primeP ≤ far r := hr.trans ((jump 32).grows _)
  have mw : far r ≤ w := (jump_order (by decide : 32 ≤ 1300) _).trans low
  have rw := ((jump 32).grows _).trans mw
  have hw := h.trans mw
  have wl : w ≤ meshDenom w := (jump 30).grows _
  have ln : meshDenom w ≤ intervals w := jump_order (by decide : 30 ≤ 40) _
  have ml := mw.trans wl
  have mn := ml.trans ln
  have farBig := p100 h
  have bigL := p100 (hw.trans wl)
  have le : candidateSize b ≤ far r :=
    start.early.trans ((by omega : aperture r ≤ denom r).trans start.order)
  have s : Short (intervals w) (shiftQ r) := (shift_short r).mono
    ((cushion hr (by decide : 30 < 32) le_rfl (by decide : 1 ≤ 100)).trans mn)
  have cap : 10*(far r+4) ≤ meshDenom w := by
    have z := Within.start (primeP_prime.two_le.trans hw) (le_refl w)
    have p := (z.weaken (by omega : 10 ≤ w)).mul ((z.weaken mw).add (z.weaken (by omega : 4 ≤ w)))
    exact (p.pay (by omega)).trans (E_le_jump _ _)
  have fine : 100*(far r+1)^4*meshDenom w ≤ intervals w := by
    have z := Within.start (primeP_prime.two_le.trans (hw.trans wl)) (le_refl (meshDenom w))
    have p := ((z.weaken ml).add (z.weaken (by omega : 1 ≤ meshDenom w))).pow
      (z.weaken (by omega : 4 ≤ meshDenom w))
    exact (((z.weaken bigL).mul p).mul z).pay (by omega) |>.trans
      ((E_le_jump 0 _).trans (jump_comp (by decide : 0 < 40) (by decide : 30 < 40)))
  have gap : (1:ℚ) ≤ far r*shiftQ r := by
    rw [shiftQ,radius,←div_eq_mul_inv]
    exact (one_le_div (Nat.cast_pos.mpr start.sp)).mpr (Nat.cast_le.mpr start.order)
  have sm : shiftQ r ≤ 1 := by
    change radius (denom r) ≤ 1
    linarith only [start.step.2.1,start.step.2.2]
  exact ⟨⟨⟨farBig,start.step.1,sm,gap,cap,fine⟩,s,mn,le_rfl,
    fun _ hz => (sz.small _ hz).mono (le.trans mn),
    fun _ hz => (sz.value _ hz).trans (Nat.cast_le.mpr le)⟩,
    sz.card.trans (le.trans mn),mw,rw⟩

#print axioms mesh_data
end ConcreteF.Windows.Arch.Assembly

