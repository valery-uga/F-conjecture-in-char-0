import ObliqueConjugate

/-!
# Allowing a multiplier chosen by the row exclusion

The multiplier has to be small only at the offered places. It may
have a more complicated expression than the index of those places.
Enlarge the depth for weak approximation while retaining the original
place set for the averaging argument.
-/
open scoped Classical
open ExplicitCurve (E)
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Signed (atCore window mem_addWin)
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_nonempty sites_mono)
open ConcreteF.Motions ConcreteF.JointWindow ConcreteF.Windows
open ConcreteF.Oblique (act)
noncomputable section
namespace ConcreteF.ObliqueMixed
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {x y : ℕ} {β τ η : ℝ} {c e : Ground} {r : Groundˣ} {m : Posn Ground}
    {T : Table Ground} {f g : T.Point → ℝ}

theorem blend (big : primeP ≤ x) (early : E x ≤ y) (hp : Valid β τ η)
    (bp : (x:ℝ)⁻¹ ≤ β) (tp : (x:ℝ)⁻¹ ≤ τ) (ep : (x:ℝ)⁻¹ ≤ η)
    (hc : c ≠ 0) (mc : RatFunc.C c ∈ opSet omegaK y)
    (me : RatFunc.C e ∈ opSet omegaK y) (mr : RatFunc.C r.val ∈ opSet omegaK (Invariant.probeDepth y))
    (wr : window (sites y) 1 r.val)
    (hf : UnitVector T f) (hg : UnitVector T g)
    (df : Near T f (act m c) (sites y) (y:ℝ)⁻¹ (jump 20 y) (E x:ℝ)⁻¹)
    (dg : ∀ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK (jump 20 y) →
      rootNorm T (shift T (act m 0 r) g-g) ≤ (E x:ℝ)⁻¹) :
    ∃ b : T.Point → ℝ, UnitVector T b ∧
      mass T.wt (fun i => τ ≤ atCore T f i ∧ τ ≤ atCore T g i ∧
        atCore T b i < level β τ) < β ∧
      rootNorm T (shift T (act m e r) b-b) ≤ 4*η := by
  let z := jump 8 y
  have high := big.trans ((E.grows _).trans early)
  have yz : y ≤ z := (jump 8).grows _
  have lz := high.trans yz
  have live : (sites y).Nonempty := Finset.nonempty_coe_sort.mp (sites_nonempty y)
  have lo := primeP_prime.pos.trans_le lz
  obtain ⟨acc,len⟩ := rates big hp bp tp ep
  have cost := (budget_paid lz (len.trans (early.trans yz))).trans
    (jump_comp (by decide : 12 < 20) (by decide : 8 < 20))
  obtain ⟨b,h,all⟩ := combine_base (m:=m*SecondChart.timesX) hc hp live
    (inv_pos.mpr (Nat.cast_pos.mpr lo)) (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr lo)) hf hg
    (df.weaken (Finset.Subset.refl _) (WordEst.inv_mono (Regular.p100 high) yz) cost acc)
    (fun r mr => (dg r (opSet_mono _ cost mr)).trans acc)
  have rs : RatFunc.C r.val ∈ opSet omegaK z := opSet_mono _ (depth_paid high) mr
  obtain ⟨u,mu,wu,hit⟩ := contracting lz (len.trans (early.trans yz))
    (displacement lz (opSet_mono _ yz mc) (opSet_mono _ yz me) rs)
  have dep : z ≤ testDepth z :=
    (E.grows _).trans ((E.grows _).trans ((E.grows _).trans (Nat.le_succ _)))
  refine ⟨b,h.unit,h.covered,all e r u (opSet_mono _ dep rs)
    (fun a ha => (wr a ha).trans one_le_two) mu (fun a ha => wu a (sites_mono yz ha)) ?_⟩
  obtain ⟨cost,win⟩ := mem_addWin.mp hit
  exact mem_addWin.mpr ⟨cost,fun a ha => win a (sites_mono yz ha)⟩

#print axioms blend
end ConcreteF.ObliqueMixed
