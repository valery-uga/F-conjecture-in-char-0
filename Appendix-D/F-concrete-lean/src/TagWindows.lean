import TagExternal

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

namespace SideFrame
variable (a : SideFrame T K A e α t)

def DualReach (L : Layers) (h : ℕ → ℕ) (win τ δ η₀ η : ℝ) (g : T.Point → ℝ)
    (F : T.Active → Prop) :=
  ∃ j < 2*stages (workError τ δ η₀ η), ∀ i, ∃ y : ↥(sites a.x) → T.Point → ℝ,
    Signed.Result T F (a.f i) g y
      (targets moveConst (pairAction Ground i) (sites a.x) win
        (h j) (4*(2*L.denom (jump h j)))) τ (level τ δ) δ η ∧
    ∀ v p, y v p ≤ 1

theorem dual_places (le : selectionDepth budget ≤ K a.b) (narrow : win ≤ cutWindow a.x)
    (ad : Adequate L (sites a.x) budget win (workError τ δ η₀ η))
    (length : jump h (2*stages (workError τ δ η₀ η)) ≤ L.steps)
    (price : ∀ j < 2*stages (workError τ δ η₀ η), primeP ≤ h j ∧ h j ≤ budget)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η₀) (hη : 0 < η)
    (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK budget)
    (hn : Tree.levels (cutError τ δ η₀/2) ≤ budget)
    (exc : TranslationExclusion T F (Z.image moveConst)
      ((δ/10^6/4)*(separationLevel (level τ δ) (δ/10^6))^2) η₀)
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (L.support moveConst 0) (2*workError τ δ η₀ η))
    (pos : 0 ≤ t) (pr : t ≤ (workPrecision τ δ η₀ η)^2/4096) :
    a.DualReach L h win τ δ η₀ η g F := by
  obtain ⟨c,hc⟩ := a.splitCuts le narrow
  have scale (i : Fin 2) : Signed.Scales moveConst (pairAction Ground i) :=
    row_motion (pairM _ i) (pairC _ i)
  obtain ⟨j,hj,all⟩ := paired_external ad scale length price ht ht1 hd hd1 he hη hz hn
    exc fg ng bg dg pos pr (fun i => (hc i).1) (fun i => (hc i).2.1)
  refine ⟨j,hj,?_⟩
  intro i
  obtain ⟨p,hp,done⟩ := all i
  exact ⟨_,done,fun v z => avg_bound T hp Subtype.val ((hc i).2.2 v) z⟩
end SideFrame
theorem two_stages {x : ℕ} {ε : ℝ} (hx : 10^6 ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ)
    (hd : (x:ℝ)⁻¹ ≤ δ) (he : (x:ℝ)⁻¹ ≤ ε) (hz : (x:ℝ)⁻¹ ≤ η) :
    2*stages (tolerance τ δ (separationError (level τ δ) (δ/10^6) ε) η) ≤ x^103 := by
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have t := tolerance_lower hx ht hd he hz
  have p := lt_of_lt_of_le (by positivity : (0:ℝ) < ((x:ℝ)^51)⁻¹) t
  unfold stages
  have k : ⌈4/(tolerance τ δ (separationError (level τ δ) (δ/10^6) ε) η)^2⌉₊ ≤ 4*x^102 := by
    rw [Nat.ceil_le,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    calc
      _ ≤ 4 / (((x:ℝ)^51)⁻¹)^2 := by gcongr
      _ = 4*(x:ℝ)^102 := by field_simp
  have z := Nat.mul_le_mul_left 2 k
  rw [←mul_assoc] at z
  exact z.trans ((Nat.mul_le_mul_right _ (by omega : 2*4 ≤ x)).trans_eq (by ring))

#print axioms SideFrame.dual_places
end ConcreteF.TriEnergy.Residual.FixedField
