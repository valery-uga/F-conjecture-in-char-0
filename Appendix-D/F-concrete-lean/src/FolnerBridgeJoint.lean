import FolnerBridgeNets

/-!
# Applying the two nets to any lifted Hesse placement

Only the actual hypotheses on named colors, net depths, certificate
production, and place comparisons remain. In particular the existence
of either net index and the validity of the group equations on the
selected rows are conclusions.
-/
open NumberField
open scoped Classical NumberField
open RationalSections.LabelHeight RationalSections.Compactness
open RationalSections.Localization (PrimeOf)
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart ConcreteF.CRT
noncomputable section
namespace ConcreteF

namespace Physical
variable {k : Type*} [Field k] {w : k} {n d : ℕ} {x y z : Pt k}

theorem small_bt (h : Good x y z) (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    small w (n+7) (bt h) := by
  have par := dParams_bdd hx hy hz
  refine ⟨Units.mk0 (tauSlope x y z) h.tauSlope_ne,
    tauSlope x y z * shift y z + tauIntercept x y z, Units.mk0 RatFunc.X RatFunc.X_ne_zero,0,
    par.1,par.2,opSet_X _ _,opSet_zero _ _,?_⟩
  intro r
  change RatFunc.X * (dT h r) = 0 + RatFunc.X * _
  rw [zero_add,dT_sub]

theorem ready_at (h : Good x y z) (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z)
    (hd : n+7 ≤ d) : Ready w d h :=
  ⟨(small_gT h hx hy hz).mono (by omega),
    (small_aT h hy hz).mono (by omega), (small_bt h hx hy hz).mono hd⟩
end Physical

open Physical
namespace Final.Joint

variable {k V : Type*} [Field k] [NumberField k] [Fintype V] [Nonempty V]
    {T : Table k} {w : k} {b n d : ℕ} {S : Finset (RatFunc k)}
    {P : V → PrimeOf k} {m₀ m l s : V → ℕ}
    [∀ v, NeZero (m₀ v)] [∀ v, NeZero (m v)] [∀ v, NeZero (l v)]
    {G : QuotientLift (𝓞 k) k (∀ v, R (P v) (m₀ v))}
    {L : NetLifts P m₀} {D : NetLifts P m} {U : NetLifts P l}
    {z : 𝓞 k} {W : V → T.Active → ℝ} {e : V → ℝ}
    {A E M pass : V → T.Active → Prop}
    {piece support : T.Active → Prop}
    {stages : Stages T.wt E (DSlots P m)}
    {B : Finset (Pt k)} {C B' : Finset (RatFunc k)}

set_option maxHeartbeats 1000000 in
theorem actual_transports (j : Joint G L w b S T.wt T.colors W e)
    (emb : G.emb = algebraMap (𝓞 k) k) (rd : G.red = reduction P m₀)
    (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (ez : RatFunc.C (G.emb z) ∈ opSet w b)
    (drdy : NetReady D w n) (urdy : NetReady U w n)
    (depth : b+5 ≤ n) (room : n+9 ≤ d)
    (short : ∀ r ∈ B, Bdd w n r) (le : ∀ v, s v + extra (P v) B ≤ l v)
    (tags : Protected T w d E)
    (st : Staged T stages C (B.image sec) B' (baseList D))
    (mov₁ : BaseMovement T w d E P m)
    (mov₂ : PlaneMovement T w d M P s B)
    (a : JointDraw (fun v => (L v).red z)) (t : TripleIndex)
    (branch : Branch T w d (j.chart_good hz ne a t) C B' piece support)
    (cmp : Comparisons T (j.chart_good hz ne a t) (B.image sec) (aUnion U B)
      piece support E M A pass) :
    Nonempty (Transports stages A pass piece) := by
  have h (i) := (j.bdd_global ez (fun u => (a u).val) i).mono depth
  have rd₀ := ready_at (j.chart_good hz ne a t) (h _) (h _) (h _) (show n+7 ≤ d by omega)
  have f := j.base_net emb rd hz ne ez drdy depth a t
  have g := j.plane_net emb rd hz ne ez urdy depth B short s le a t
  obtain ⟨data⟩ := data_of_nets urdy room mov₁ mov₂ f g
  exact ⟨transports rd₀ tags st branch cmp data⟩

#print axioms actual_transports
end Final.Joint
end ConcreteF
