import ResidualRates

/-!
# The horizontal frame and the singleton-place conclusion on regular certificates

The same two side witnesses work for every bounded regular linear list.
An outside witness for small additive translations may be supplied
after selection of the frame. The translation-exclusion tests follow
from the regular certificate on the original color table.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 5400
set_option maxHeartbeats 1800000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {T : Table Ground} {K : Size} {x d : ℕ} {α τ δ η : ℝ}
    {F : T.Active → Prop} {g : T.Point → ℝ} {h : ℕ → ℕ}
    {B : Finset (RatFunc Ground)}

abbrev RegularFrame (T : Table Ground) (K : Size) (x : ℕ) (α : ℝ) :=
  SideFrame T (H 0 K) (E (frameSize x)) (frameDepth K x) α (frameRate (frameSize x))

theorem frame_le (x : ℕ) : x ≤ frameSize x := (star_ge x).trans (frame_ge x)

theorem input_big (big : primeP ≤ x) : primeP ≤ E (frameSize x) :=
  (frame_big big).trans (E.grows _)

theorem reciprocal_frame (big : primeP ≤ x) :
    (frameSize x:ℝ)⁻¹ ≤ (x:ℝ)⁻¹ :=
  inv_anti₀ (budget_pos big) (Nat.cast_le.mpr (frame_le x))

theorem regular_frame (K : Size) (big : primeP ≤ x)
    (ha : (x:ℝ)⁻¹ ≤ α) (ha1 : α ≤ 1)
    (test : T.tests omegaK d) (bd : T.Boundary omegaK d)
    (ex : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card)
    (lim : frameDepth K x + 3 ≤ d) :
    Nonempty (RegularFrame T K x α) := by
  have high := frame_big big
  have pos : 0 < α := (inv_pos.mpr (budget_pos big)).trans_le ha
  have rate := rate_pos high
  have pay := rate_paid high
  have lo : E (frameSize x) ≤ d :=
    ((H 1 (H 0 K)).grows _).trans ((Nat.le_add_right _ _).trans lim)
  have hd := primeP_prime.pos.trans_le ((input_big big).trans lo)
  have sm : 1/(d:ℝ) ≤ frameRate (frameSize x) := by
    rw [one_div]
    exact inverse_lower rate (pay.trans (Nat.cast_le.mpr lo))
  exact signed_horizontal (H 0 K) (input_big big) pos ha1 rate
    (rate_coverage high ((reciprocal_frame big).trans ha)) pay test bd ex hd sm lim

def starScalars (x : ℕ) := Row.scalars omegaK (Row.cap (Row.wide (starInput x)))

private theorem scalar_depth {a b : ℕ} (le : a ≤ b) (z : Ground) (hz : z ∈ Row.scalars omegaK a) :
    RatFunc.C z ∈ opSet omegaK b :=
  opSet_mono omegaK le (Row.scalar_iff.mp hz)

private theorem star_cap (big : primeP ≤ x) :
    Row.cap (Row.wide (starInput x)) ≤ frameSize x := by
  have h := (((by decide : 100 ≤ 10^6).trans (million big)).trans (star_ge x))
  exact (ExplicitCurve.P.grows (Row.cap (Row.wide (starInput x)))).trans (Row.need_wide h)

section
attribute [local irreducible] Row.cap Row.wide frameSize starInput

set_option maxHeartbeats 300000 in
theorem star_small (big : primeP ≤ x) (z : Ground) (hz : z ∈ starScalars x) :
    RatFunc.C z ∈ opSet omegaK (frameSize x) :=
  scalar_depth (a := Row.cap (Row.wide (starInput x))) (b := frameSize x)
    (star_cap big) z hz
end

theorem regular_exclusion (big : primeP ≤ x)
    (st : (x:ℝ)⁻¹ ≤ τ) (ht1 : τ ≤ 1) (sd : (x:ℝ)⁻¹ ≤ δ) (hd1 : δ ≤ 1)
    (labels : B ⊆ opSet omegaK x) (linear : ∀ y ∈ B, isSection y)
    (test : T.tests omegaK d)
    (ex : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card)
    (lim : frameSize x ≤ d) (sub : ∀ i, F i → Physical.Cert B (T.colors i)) :
    TranslationExclusion T F ((starScalars x).image moveConst)
      (exclusionLoss τ δ) (starRate x) := by
  have high := (((by decide : 100 ≤ 10^6).trans (million big)).trans (star_ge x))
  have pos := inv_pos.mpr (budget_pos big)
  have hd := primeP_prime.pos.trans_le ((frame_big big).trans lim)
  exact Row.regular_constant T (loss_bounds (pos.trans_le st) ht1 (pos.trans_le sd) hd1)
    high (loss_inverse big st sd) (labels.trans (opSet_mono _ (star_ge x))) linear
    test (expand_twice hd ex) lim F sub

def regularLayers (a : RegularFrame T K x α) (big : primeP ≤ x)
    (h : ℕ → ℕ) (τ δ η : ℝ) :=
  a.layer (input_big big) h (roundsAt τ δ (starRate x) η)

theorem regular_places (a : RegularFrame T K x α) (big : primeP ≤ x)
    (st : (x:ℝ)⁻¹ ≤ τ) (ht1 : τ ≤ 1) (sd : (x:ℝ)⁻¹ ≤ δ) (hd1 : δ ≤ 1)
    (sη : (x:ℝ)⁻¹ ≤ η)
    (labels : B ⊆ opSet omegaK x) (linear : ∀ y ∈ B, isSection y)
    (test : T.tests omegaK d)
    (ex : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card)
    (lim : frameSize x ≤ d) (sub : ∀ i, F i → Physical.Cert B (T.colors i))
    (charge : Charges K a.b (roundsAt τ δ (starRate x) η) h)
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g ((regularLayers a big h τ δ η).support moveConst 0)
      (2*workError τ δ (starRate x) η)) :
    let N := roundsAt τ δ (starRate x) η
    let L := regularLayers a big h τ δ η
    L.atDepth 0 ≤ H 0 K a.b ∧
    (∀ j ≤ N, 4*(2*L.denom (jump h j)) ≤ offerLimit K a.b j) ∧
    a.Reach L h (cutWindow a.x) τ δ (starRate x) η g F := by
  have high := frame_big big
  have pos := inv_pos.mpr (budget_pos big)
  have sp := (inv_pos.mpr (budget_pos high)).trans_le (star_precision big)
  have inv := reciprocal_frame big
  have lower := inv_anti₀ (budget_pos high) (Nat.cast_le.mpr (E.grows (frameSize x)))
  have ab := a.large.trans ((E.grows a.x).trans a.window)
  have sb := (E.grows _).trans ab
  have exc := regular_exclusion big st ht1 sd hd1 labels linear test ex lim sub
  apply a.adaptive (input_big big) (pos.trans_le st) ht1 (pos.trans_le sd) hd1 sp
    (pos.trans_le sη) (lower.trans (inv.trans st)) (lower.trans (inv.trans sd))
    (lower.trans (star_precision big)) (lower.trans (inv.trans sη)) charge
    (fun z hz => opSet_mono _ sb (star_small big z hz)) exc fg ng bg dg (rate_pos high).le
  exact rate_motion high (inv.trans st) (inv.trans sd) (star_precision big) (inv.trans sη)

#print axioms regular_frame
#print axioms regular_exclusion
#print axioms regular_places
end ConcreteF.TriEnergy.Residual.FixedField
