import GroupThree

/-! Assemble the unstarred witness at the specified index. Three joins
are used. Their thresholds depend on the initial loss before any choice
of the final drift. -/
open scoped Classical
open RatFunc (C X)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (E Size)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular (p100 multiplied_inv)
variable {K : Size} {s r j u b : ℕ} {T : Table Ground}
    {A : ↥(sites s) → T.Active → Prop} {y z : Pt Ground}

def advance2 (r : ℕ) := E (E r)
def advance5 (r : ℕ) := E (E (E (advance2 r)))

structure Parts (K : Size) (T : Table Ground) (A : ↥(sites s) → T.Active → Prop)
    (y z : Pt Ground) (j u b r : ℕ) (α : ℝ) where
  f : ↥(sites s) → T.Point → ℝ
  g : ↥(sites s) → T.Point → ℝ
  h : ↥(sites s) → T.Point → ℝ
  l : ↥(sites s) → T.Point → ℝ
  turns : Family T f (fun i => torus y z i.val (rise K (j+9) (advance2 r)) (loss (advance2 r))) (loss (E (advance2 b)))
  base : Family T g (fun i => axisSet (baseAt y) i.val (rise K (j+14) r) (loss r)) (loss (E (advance2 b)))
  low : Family T h (lower s (rise K (j+9) (advance2 r)) (advance2 r)) (loss (E (advance2 b)))
  square : placed T (X^2) s (rise K (j+14) r) r (loss (E (advance2 b))) l
  hitF : Tracks T A f (loss u) α
  hitG : Tracks T A g (loss u) α
  hitH : Tracks T A h (loss u) α
  hitL : Tracks T A l (loss u) α

theorem assemble {α : ℝ} (a : Parts K T A y z j u b r α)
    (big : primeP ≤ u) (ub : E u ≤ b) (late : E (advance2 b) ≤ r)
    (hy : Bdd omegaK r y) (hm : C (sideM y z) ∈ opSet omegaK r) :
    ∃ w : ↥(sites s) → T.Point → ℝ,
      Family T w (fun i => tests false false i.val (rise K j (advance5 r)) (loss (advance5 r))) (4*loss b) ∧
      Tracks T A w (loss (advance2 u)) (4*α+loss u) := by
  have high := big.trans ((E.grows _).trans ub)
  have up : b ≤ advance2 b := (E.grows _).trans (E.grows _)
  have bn := high.trans up
  have du : loss (advance2 b) ≤ loss u :=
    WordEst.inv_mono (p100 big) ((E.grows _).trans (ub.trans up))
  obtain ⟨l,lf,lh⟩ := join_base (K:=K) (j:=j+9) (D:=fun i : ↥(sites s) => i.val)
    bn late du (top big) du (top big) le_rfl a.turns a.base
  have lc := a.hitF.join a.hitG lh
  obtain ⟨v,vf,vc⟩ := three (K:=K) (j:=j+9) bn late du (top big) du (top big) le_rfl
    a.low a.square a.hitH a.hitL
  have q := high.trans (E.grows _)
  have small : 4*loss (advance2 b) ≤ loss (E b) := by
    simpa [advance2] using multiplied_inv q ((by decide : 4 ≤ 100).trans (p100 q))
      (Budget.ground_le_E (E b))
  have rr : r ≤ advance2 r := (E.grows _).trans (E.grows _)
  have ebr : E b ≤ advance2 r := (E.mono up).trans (late.trans rr)
  have fee : loss b ≤ loss (E u) := WordEst.inv_mono (p100 (big.trans (E.grows _))) ub
  have fee' : loss b ≤ loss u := WordEst.inv_mono (p100 big) ((E.grows _).trans ub)
  have first := raise_bound lf (pos bn).le (WordEst.inv_mono (p100 q) (E.grows _))
  have second := raise_bound vf (mul_nonneg (by norm_num) (pos bn).le) small
  obtain ⟨w,fw,cw⟩ := quadratic_join (K:=K) (j:=j) (D:=fun i : ↥(sites s) => i.val)
    high ebr fee (top (big.trans (E.grows _))) fee' (top big) le_rfl
    (hy.mono rr) (opSet_mono _ rr hm) first second
  have th := beta_price big le_rfl le_rfl
  have h := (lc.weaken (fun _ _ h => h) th le_rfl).join (vc.weaken (fun _ _ h => h) th le_rfl) cw
  exact ⟨w,fw,h.weaken (fun _ _ h => h)
    (beta_price (big.trans (E.grows _)) le_rfl (WordEst.inv_mono (p100 big) (E.grows _)))
    (by linarith only [pos big])⟩

#print axioms assemble
end ConcreteF.Windows.Observe
