import ResidualSigned
import SignedCutExperiment

/-!
# From a signed side frame to local witnesses

This is the input to the exclusion of translation-invariant vectors.
The front of the arithmetic tree has already selected its common
window and the two side witnesses. All cut families of suitable depth
and precision are available simultaneously.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {T : Table Ground} {K : Size} {A e d : ℕ} {t α win : ℝ}
    {τ δ η₀ η : ℝ} {F : T.Active → Prop} {g : T.Point → ℝ}
    {Z : Finset Ground} {L : Layers} {h : ℕ → ℕ} {budget : ℕ}

def cutDenom (x : ℕ) := 4*precision x

theorem cutDenom_pos {x : ℕ} (big : primeP ≤ x) : 0 < cutDenom x :=
  Nat.mul_pos (by decide) ((by decide : 0 < 100).trans_le (precision_lower big))

theorem cutDenom_paid {x : ℕ} (big : primeP ≤ x) : cutDenom x ≤ E x := by
  have high : 480 ≤ x :=
    (show 480 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans big)
  have lo := primeP_prime.two_le.trans big
  have x' := Within.start lo (Nat.le_refl _)
  have four := Within.start lo (show 4 ≤ x by omega)
  have six := Within.start lo (show 6 ≤ x by omega)
  exact (four.mul ((x'.weaken high).mul (x'.pow six))).pay (by omega)

def cutWindow (x : ℕ) := (cutDenom x:ℝ)⁻¹

theorem cutWindow_eq (x : ℕ) : cutWindow x = (4*(precision x:ℝ))⁻¹ := by
  rw [cutWindow,cutDenom,Nat.cast_mul,Nat.cast_ofNat]

namespace SideFrame
variable (a : SideFrame T K A e α t)

theorem splitCuts (le : d ≤ K a.b) (narrow : win ≤ cutWindow a.x) :
    ∃ c : Fin 2 → ↥(sites a.x) → T.Point → ℝ, ∀ i,
      PairOutput T (a.f i) (c i) t ∧
      PairMotion T (c i) t (allGroups (pairAction Ground i) (sites a.x) win d) ∧
      ∀ v p, |c i v p| ≤ 1 := by
  have good := eligible_allMul (sites a.x) d (precision a.x)
    (narrow.trans_eq (cutWindow_eq a.x))
  have enlarged : Eligible (sites a.x) (K a.b) (precision a.x) (queries (sites a.x) win d) :=
    ⟨fun C _ h => opSet_mono _ le (good.small C _ h),good.near⟩
  exact a.divide (queries (sites a.x) win d) enlarged

def Reach (L : Layers) (h : ℕ → ℕ) (win τ δ η₀ η : ℝ) (g : T.Point → ℝ)
    (F : T.Active → Prop) :=
  ∀ i, ∃ j < stages (workError τ δ η₀ η), ∃ y : ↥(sites a.x) → T.Point → ℝ,
    Signed.Result T F (a.f i) g y
      (targets moveConst (pairAction Ground i) (sites a.x) win
        (h j) (4*(2*L.denom (jump h j)))) τ (level τ δ) δ η ∧
    ∀ v p, y v p ≤ 1

theorem places (le : selectionDepth budget ≤ K a.b) (narrow : win ≤ cutWindow a.x)
    (ad : Adequate L (sites a.x) budget win (workError τ δ η₀ η))
    (length : jump h (stages (workError τ δ η₀ η)) ≤ L.steps)
    (price : ∀ j < stages (workError τ δ η₀ η), primeP ≤ h j ∧ h j ≤ budget)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η₀) (hη : 0 < η)
    (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK budget)
    (hn : Tree.levels (cutError τ δ η₀/2) ≤ budget)
    (exc : TranslationExclusion T F (Z.image moveConst)
      ((δ/10^6/4)*(separationLevel (level τ δ) (δ/10^6))^2) η₀)
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (L.support moveConst 0) (2*workError τ δ η₀ η))
    (pos : 0 ≤ t) (pr : t ≤ (workPrecision τ δ η₀ η)^2/4096) :
    a.Reach L h win τ δ η₀ η g F := by
  obtain ⟨c,hc⟩ := a.splitCuts le narrow
  intro i
  obtain ⟨side,motion,pt⟩ := hc i
  have scale : Scales moveConst (pairAction Ground i) :=
    row_motion (pairM _ i) (pairC _ i)
  obtain ⟨j,hj,p,hp,done⟩ := external ad scale length price ht ht1 hd hd1 he hη hz hn
    exc fg ng bg dg pos pr side motion
  exact ⟨j,hj,_,done,fun v z => avg_bound T hp Subtype.val (pt v) z⟩

#print axioms splitCuts
#print axioms places
end SideFrame
end ConcreteF.TriEnergy.Residual.FixedField
