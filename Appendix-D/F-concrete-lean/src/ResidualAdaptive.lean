import ResidualPlaces

/-!
# Adaptive place requests inside the selected horizontal window

The caller may choose a new expression depth after each previous
denominator. The continuation bound K pays for those choices. The
window, both side functions and the earlier requests are shared by
the two instances of the signed selection lemma.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 5400
set_option maxHeartbeats 1500000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {T : Table Ground} {K : Size} {A e d : ℕ} {t α : ℝ}
    {τ δ η₀ η : ℝ} {F : T.Active → Prop} {g : T.Point → ℝ}
    {Z : Finset Ground} {h : ℕ → ℕ}

def roundsAt (τ δ η₀ η : ℝ) := stages (workError τ δ η₀ η)

def Charges (K : Size) (b N : ℕ) (h : ℕ → ℕ) :=
  ∀ i < N, primeP ≤ h i ∧ h i ≤ K (offerLimit K b i)

theorem Charges.endBound {b N : ℕ} (work : Charges K b N h) (i : ℕ) (hi : i < N) :
    primeP ≤ h i ∧ h i ≤ offerLimit K b N := by
  obtain ⟨p,s⟩ := work i hi
  exact ⟨p,s.trans (((E.grows _).trans_eq (charge_offer K b i)).trans
    ((stage_incr K b hi).trans (E.grows _)))⟩

theorem million (big : primeP ≤ A) : 10^6 ≤ A :=
  (show 10^6 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans big)

namespace SideFrame
variable (a : SideFrame T (H 0 K) A e α t) (big : primeP ≤ A)

def layer (h : ℕ → ℕ) (N : ℕ) : Layers :=
  planned K a.b (cutDenom a.x) (cutDenom_pos (big.trans a.large)) (sites a.b) (sites a.x) h N

include big in
theorem adaptive
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η₀) (hη : 0 < η)
    (st : (A:ℝ)⁻¹ ≤ τ) (sd : (A:ℝ)⁻¹ ≤ δ) (se : (A:ℝ)⁻¹ ≤ η₀) (sη : (A:ℝ)⁻¹ ≤ η)
    (charge : Charges K a.b (roundsAt τ δ η₀ η) h)
    (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK a.b)
    (exc : TranslationExclusion T F (Z.image moveConst)
      ((δ/10^6/4)*(separationLevel (level τ δ) (δ/10^6))^2) η₀)
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g ((a.layer big h (roundsAt τ δ η₀ η)).support moveConst 0)
      (2*workError τ δ η₀ η))
    (pos : 0 ≤ t) (pr : t ≤ (workPrecision τ δ η₀ η)^2/4096) :
    let N := roundsAt τ δ η₀ η
    let L := a.layer big h N
    L.atDepth 0 ≤ H 0 K a.b ∧
    (∀ j ≤ N, 4*(2*L.denom (jump h j)) ≤ offerLimit K a.b j) ∧
    a.Reach L h (cutWindow a.x) τ δ η₀ η g F := by
  intro N L
  have xb := (E.grows a.x).trans a.window
  have ab := a.large.trans xb
  have high := big.trans ab
  have size := million high
  have width := cutDenom_pos (big.trans a.large)
  have tol := inv_anti₀ (budget_pos big) (Nat.cast_le.mpr ab)
  have steps : N ≤ a.b^103 :=
    stages_le_pow size (tol.trans st) (tol.trans sd) (tol.trans se) (tol.trans sη)
  have cap : ∀ v : Place, Sum.inr v ∈ sites a.b → Ideal.absNorm v.asIdeal ≤ ExplicitCurve.P a.b :=
    fun v hv => ((sites_fin a.b v).mp hv).trans (ExplicitCurve.P.grows _)
  obtain ⟨ad,hn,price,fit⟩ := planned_ready (K := K) (N := N) size high
    ((sites_card (big.trans a.large)).trans a.window) width
    ((cutDenom_paid (big.trans a.large)).trans a.window) (sites_mono xb) cap
    (show (cutDenom a.x:ℝ)⁻¹ ≤ cutWindow a.x from le_rfl)
    (tol.trans st) (tol.trans sd) (tol.trans se) (tol.trans sη) rfl charge
  have le := (E.grows _).trans (bill size steps K)
  exact ⟨price,fit,a.places le le_rfl ad le_rfl charge.endBound ht ht1 hd hd1 he hη
    (fun z h => opSet_mono _ (final_big _ _ _) (hz z h)) hn exc fg ng bg dg pos pr⟩

#print axioms adaptive
end SideFrame
end ConcreteF.TriEnergy.Residual.FixedField
