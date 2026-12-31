import ReturnPair
import ReturnClock
open RationalSections.LabelHeight (isSection)

/-! An original-plane quadratic family that follows the marked witnesses in the transformed chart. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (atCore workPrecision workError)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.TwoCenter (dilation)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1150000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x r s w : ℕ} {τ δ η ρ : ℝ}
  {f : ↥(sites s) → T.Point → ℝ} {g : T.Point → ℝ} {h z : RatFunc Ground}
variable {u b : ℕ} {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {A : T.Active → Prop} {α β : ℝ}

variable {j : ℕ} (K : Size)

open ConcreteF.SecondChart (Good Bdd gT sec)
variable {a y c : Pt Ground} {j : ℕ}

open Observe
variable {d n l : ℕ}
variable {q t e : ℕ} {B : ↥(sites s) → T.Active → Prop}

open ConcreteF.TriEnergy.Positive (Family singles)
open RatFunc (X)
variable {v : ℕ}

variable {w₁ d₁ w₂ d₂ : ℕ}


def finalLevel (u : ℕ) := loss (advance2 (matchSeed u))

theorem return_main (core : ChartCore T)
    (big : primeP ≤ p) (pu : p+18 ≤ u) (low : jump 1010 (matchSeed u) ≤ b)
    (early : payStart b ≤ v) (vs : v ≤ s) (sw : E s ≤ w)
    (h : Good a y c) (ha : Bdd omegaK p a) (hy : Bdd omegaK p y) (hc : Bdd omegaK p c)
    (sub : ∀ i, A i → LinearChild.shared T p (gT h) i)
    (fam : Family T f (retained y c s w (rise K 851 w)) (2*loss v))
    (cf : mass T.wt (emptyAt T A f (commonLevel u)) ≤ 45*loss u)
    (base : Affine T p u v n η) (nn : 0 ≤ η) (fee : η ≤ loss (payTwo b))
    (dep : rise K 851 w ≤ n) (room : rise K 851 w ≤ actionDepth) :
    ∃ r, w ≤ r ∧ K r ≤ rise K 851 w ∧
    ∃ z : ↥(sites s) → T.Point → ℝ,
      Family T z (fun i => Observe.tests false false i.val (K r) (loss r)) (4*loss b) ∧
      Tracks T (marked T A u f) z (finalLevel u) (441*loss u) := by
  obtain ⟨l,wl,kl,⟨left⟩,r,lr,kr,⟨right⟩⟩ := run_pair K core big pu low early vs sw
    h ha hy hc sub fam cf room
  have hi := big.trans (by omega : p ≤ u)
  have hm := hi.trans ((jump 610).grows _)
  have mb := ((jump 1010).grows _).trans low
  have hb := hm.trans mb
  have ev : payTwo b ≤ v := (jump_order (by decide : 10 ≤ 400) _).trans early
  have hv := hb.trans (((jump 10).grows _).trans ev)
  have sw' := (E.grows _).trans sw
  have vl := vs.trans (sw'.trans wl)
  have vr := vl.trans lr
  have d : rise K 14 (E r) ≤ rise K 30 r :=
    ((rise K 14).mono (E_le_jump 0 _)).trans (rise_after K (by decide) (by decide))
  have qr := d.trans kr
  have dl : rise K 14 (E r)+2 ≤ rise K 450 l :=
    (Nat.add_le_add qr (by decide : 2 ≤ 9)).trans
      (rise_prep K (p100 (hv.trans vl)) (by decide))
  have cap := (Nat.le_add_right _ 2).trans (dl.trans kl)
  have paid := ((rise K 14).grows _).trans (cap.trans room)
  obtain ⟨parts⟩ := return_parts (j:=0) K left right core.core big (by omega) low ev vs sw' wl
    (E.mono lr) (E.grows _) paid cap dl d (cap.trans dep) h hy hc base nn fee fam
    (mul_nonneg (by norm_num) (pos hv).le)
    (mul_le_mul_of_nonneg_left (WordEst.inv_mono (p100 (hb.trans ((jump 10).grows _))) ev)
      (by norm_num)) (fun i b => (sub i b).1)
  have high := (E_le_jump 1010 _).trans low
  have late : E (advance2 b) ≤ E r := (Price.budget (Price.budget (E_le_jump 0 _))).trans
    ((jump_order (by decide : 2 ≤ 10) _).trans (ev.trans (vr.trans (E.grows _))))
  have ur := ((jump 610).grows u).trans (mb.trans (((jump 10).grows _).trans
    (ev.trans (vr.trans (E.grows _)))))
  obtain ⟨z,hz,mz⟩ := assemble parts hm high late (hy.mono ((by omega : p ≤ u).trans ur))
    (opSet_mono _ ((by omega : p+2 ≤ u).trans ur) (sideM_mem hy hc))
  have up : E r ≤ advance5 (E r) := (E.grows _).trans ((E.grows _).trans
    ((E.grows _).trans ((E.grows _).trans (E.grows _))))
  obtain ⟨k1,k2⟩ := return_cap K (E r)
  have inv : loss (matchSeed u) ≤ loss u := WordEst.inv_mono (p100 hi) ((jump 610).grows _)
  have bp := hv.trans (vr.trans ((E.grows _).trans up))
  exact ⟨_,wl.trans (lr.trans ((E.grows _).trans up)),k1.trans (k2.trans cap),z,
    Family.relax T hz (mul_nonneg (by norm_num) (pos hb).le) le_rfl (fun _ => test_mono bp le_rfl k1),
    mz.trans (by linarith only [inv])⟩

#print axioms return_main
end ConcreteF.Windows.Regular

