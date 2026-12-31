import ObserveMatrixPoint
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
variable {B : ℕ} {h l : RatFunc Ground}
open Fluct (anchorMatrix)
variable {r σ : Ground} {X Y Z u : RatFunc Ground}
open Fluct (delta trip digits independent)
open RationalSections.FourShifts (Triple)
variable {H M K : ℕ}

structure Design (linear starred : Bool) (v : AllPlaces Ground) (B H M : ℕ)
    (X Y Z : RatFunc Ground) where
  u : RatFunc Ground
  σ : Ground
  r : Fin H → Ground
  off : ∀ c : Ground, X-Y ≠ C c * (Z+u-Y)
  tiny : Tiny B H M σ
  short : u ∈ box linear v (lineDepth B) (E B:ℝ)⁻¹
  gen : General linear starred (lineDepth B) (Z+u-Y)
  dir : Z+u-Y ∈ box linear v (lineDepth B) (rowPrice B)
  anchor : Anchor linear B X ∧ Anchor linear B Y ∧ Anchor linear B Z
  nz : ∀ i, r i ≠ 0
  inj : Function.Injective r
  depth : ∀ i, C (r i) ∈ opSet omegaK (lineDepth B)
  near : ∀ i, placeNorm v (r i-1) ≤ (E B:ℝ)⁻¹

theorem design (big : primeP ≤ B) (hv : v ∈ sites B) (hh : H ≤ B)
    (hx : Anchor linear B X) (hy : Anchor linear B Y) (hz : Anchor linear B Z)
    (tr : transverse (X-Y) (Z-Y)) (starred : Bool) (M : ℕ) :
    Nonempty (Design linear starred v B H M X Y Z) := by
  obtain ⟨u,off,short,gen,dir⟩ := offset_transverse big hv hy hz starred tr
  rw [show Z-Y+u = Z+u-Y by ring] at off gen dir
  obtain ⟨σ,small⟩ := tiny big H M
  have be := E.grows B
  obtain ⟨p,inj,cap⟩ := near_units (big.trans be) (hh.trans (be.trans (P.grows _)))
  exact ⟨⟨u,σ,fun i => (p i).val,off,small,short,gen,dir,⟨hx,hy,hz⟩,fun i => (p i).ne_zero,
    fun _ _ e => inj (Units.ext e),fun i => opSet_mono _ (Nat.le_add_right _ 2) (cap i).1,
    fun i => ((cap i).2 _ (Residual.FixedField.sites_mono be hv)).le⟩⟩

namespace Design
variable (d : Design linear starred v B H M X Y Z)
def mat := anchorMatrix X Y (Z+d.u) d.σ

theorem rows (big : primeP ≤ B) (i : Fin H) :
    let q := d.mat.row (d.r i)
    let S := box linear v (lineDepth B+7) (11*margin B)
    q.1-Y ∈ S ∧ q.2.1-Z ∈ S ∧ q.2.2-X ∈ S :=
  row_close big d.tiny.1 (d.nz i) (d.depth i) (d.near i)
    (basic_diff big d.anchor.1 d.anchor.2.1) d.short d.dir

#print axioms rows
end Design
end ConcreteF.Windows.Observe
