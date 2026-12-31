import PoleAxisOffer

open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites width)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.JointWindow (Near UnitVector)
open ConcreteF.TwoCenter (dilation)
open ConcreteF.Child (rate reps)
open ConcreteF.Oblique (Sample)
open RatFunc (C X)
open ExplicitCurve (E P)
noncomputable section
open ConcreteF.Windows.Second.LineTest
namespace ConcreteF.Windows.PoleWork.Context.AxisWindow
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x : ℕ} {b : Context T x}
variable {m : Posn Ground} (v : b.AxisWindow m)
theorem large : primeP ≤ v.r := (AxisPrice.amount_big b).trans v.low

theorem ratio_short (w : b.RayAnchor) : (E v.r+3)+2 ≤ w.sampleSize := by
  have low := (E_le_jump 20 v.r).trans v.high
  have l := (RayStage.prep b.large (by decide : 361 < 500)).trans w.low
  exact (show E v.r+3+2 ≤ w.r by omega).trans ((jump 20).grows _)

theorem take {u : ℕ} (big : primeP ≤ u) (le : E u ≤ (AxisPrice.amount b)) (sz : (u:ℝ)⁻¹ ≤ (AxisPrice.sideLevel b))
    {o : RatFunc Ground}
    (dr : Near T v.f (dilation o) (sites v.r) (v.r:ℝ)⁻¹ (jump 20 v.r) (AxisPrice.requested b)) :
    Nonempty (Sample T v.f o (AxisPrice.sideLevel b) (u:ℝ)⁻¹ (E v.r+3)) := by
  have t := WordEst.inv_pos_of (Regular.p100 big)
  have t1 : (u:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le big)
  have pos := t.trans_le sz
  obtain ⟨num,_,acc⟩ := ConcreteF.Windows.Second.count_rate big sz
  obtain ⟨r,inj,ok⟩ := Child.samples_mul v.large (Child.samples_cap _) (Child.samples_width v.large)
    (num.trans (le.trans (v.low.trans (P.grows _))))
  have q := (WordEst.inv_mono ((Regular.p100 big).trans (E.grows _)) le).trans acc
  have dep : E v.r+1 ≤ jump 20 v.r :=
    (Nat.add_le_add (E_le_jump 0 v.r) (by decide : 1 ≤ 9)).trans
      (RayStage.prep (Regular.p100 v.large) (by decide))
  have motion := dr.weaken (Finset.Subset.refl _) (ConcreteF.Windows.Second.width_step v.large) dep q
  refine ⟨⟨r,inj,fun i l => ChildSide.ratio_mem (JointWindow.atMul.mp (ok i)).1
    (JointWindow.atMul.mp (ok l)).1,?_⟩⟩
  intro F
  exact ChildSide.no_return (Child.reps_pos t pos) F (fun i => dilation o (r i))
    v.unit pos (Child.returns_bound t t1 pos) (fun i => motion _ (ok i))

theorem both :
    Nonempty (Sample T v.f (m 0) (AxisPrice.sideLevel b) (AxisPrice.stepOne b) (E v.r+3)) ∧
    Nonempty (Sample T v.f (m X) (AxisPrice.sideLevel b) (AxisPrice.stepTwo b) (E v.r+3)) :=
  ⟨v.take (AxisPrice.prim_big b) ((AxisPrice.to_secnd b).trans ((E.grows _).trans (AxisPrice.to_amount b))) (AxisPrice.prim_level b) v.atZero,
    v.take (AxisPrice.secnd_big b) (AxisPrice.to_amount b) (AxisPrice.secnd_level b) v.atVar⟩

#print axioms both
end ConcreteF.Windows.PoleWork.Context.AxisWindow
