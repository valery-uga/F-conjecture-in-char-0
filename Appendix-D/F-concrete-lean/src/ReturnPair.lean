import ReturnParts
open RationalSections.LabelHeight (isSection)

/-! Two branches use the same family on the transformed table, with outer tests reserved for both. -/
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


theorem run_pair (core : ChartCore T)
    (big : primeP ≤ p) (pu : p+18 ≤ u) (low : jump 1010 (matchSeed u) ≤ b)
    (early : payStart b ≤ v) (vs : v ≤ s) (sw : E s ≤ w)
    (h : Good a y c) (ha : Bdd omegaK p a) (hy : Bdd omegaK p y) (hc : Bdd omegaK p c)
    (sub : ∀ i, A i → LinearChild.shared T p (gT h) i)
    (fam : Family T f (retained y c s w (rise K 851 w)) (2*loss v))
    (cf : mass T.wt (emptyAt T A f (commonLevel u)) ≤ 45*loss u)
    (room : rise K 851 w ≤ actionDepth) :
    ∃ l, w ≤ l ∧ rise K 450 l ≤ rise K 851 w ∧
      Nonempty (JoinedSide T A y c baseShift (parentRow y c) s l (rise K 450 l)
        (seedOne u) (seedTwo u) (payOne b) (payTwo b) (45*loss u)) ∧
    ∃ r, l ≤ r ∧ rise K 30 r ≤ rise K 431 l ∧
      Nonempty (JoinedSide T A y c (Row.motion (X^2)) (dilation (sec y)) s r (rise K 30 r)
        (seedOne u) (seedTwo u) (payOne b) (payTwo b) (45*loss u)) := by
  have hi := big.trans (by omega : p ≤ u)
  have hb := hi.trans (((jump 610).grows _).trans (((jump 1010).grows _).trans low))
  have q : p+18 ≤ seedOne u := pu.trans ((jump 590).grows _)
  have qt : seedOne u ≤ seedTwo u := jump_order (by decide : 590 ≤ 600) _
  have te : seedTwo u ≤ payTwo b :=
    (jump_order (by decide : 600 ≤ 610) _).trans (((jump 1010).grows _).trans
      (low.trans ((jump 10).grows _)))
  have eb : planeCost (payTwo b) ≤ payOne b := jump_comp (by decide) (by decide)
  have bv : planeCost (payOne b) ≤ v :=
    (show jump 155 (jump 170 b) ≤ jump 400 b from jump_comp (by decide) (by decide)).trans early
  have fee : primeP ≤ planeCost (payOne b) :=
    hb.trans (((jump 170).grows _).trans ((jump 155).grows _))
  have hs := (fee.trans bv).trans vs
  have vw := vs.trans ((E.grows _).trans sw)
  have hw := (fee.trans bv).trans vw
  have nn : 0 ≤ 2*loss v := mul_nonneg (by norm_num) (pos (fee.trans bv)).le
  have pr : 2*loss v ≤ 2*loss (planeCost (payOne b)) :=
    mul_le_mul_of_nonneg_left (WordEst.inv_mono (p100 fee) bv) (by norm_num)
  obtain ⟨l0,l1,_⟩ := return_rates hi
  have miss : mass T.wt (emptyAt T A f (planeLevel (seedOne u))) ≤ 45*loss u :=
    (mass_mono T.wt_nn (fun i h => ⟨h.1,fun ⟨k,e⟩ => h.2 ⟨k,l0.trans e⟩⟩)).trans cf
  have eq : Row.motion (1:RatFunc Ground) = Signed.moveConst := by
    funext t; simp [Row.motion,Signed.moveConst]
  have ax : Signed.Scales (Row.motion 1) (parentRow y c) := by rw [eq]; exact Signed.row_motion _ _
  have comm : ∀ u v : Ground, Commute (Row.motion 1 u) (baseShift v) := by rw [eq]; exact comm_base
  obtain ⟨l,wl,kl,left⟩ := return_branch (j:=450) K core big q qt te eb (bv.trans vw) hs sw
    h ha hy hc sub (.inl rfl) (Signed.base_motion (sideM y c) (sideC y c)) ax comm nn pr
    (project_retained hw le_rfl le_rfl nn le_rfl fam (.inr rfl)) miss l1 room
  have paid := (rise_order K (by decide : 431 ≤ 450) _).trans kl
  have scale (x : RatFunc Ground) : Signed.Scales (Row.motion x) (dilation (sec y)) :=
    ⟨Alignment.shift0 _,Row.motion_add _,fun u v =>
      mul_inv_eq_iff_eq_mul.mp (TwoCenter.conj_motion (sec y) x u v)⟩
  refine ⟨l,wl,kl,left,?_⟩
  exact return_branch (j:=30) K core big q qt te eb (bv.trans (vw.trans wl)) hs (sw.trans wl)
    h ha hy hc sub (.inr rfl) (scale _) (scale _) (JointWindow.shift_commute _ _) nn pr
    (project_retained hw wl paid nn le_rfl fam (.inl rfl)) miss l1 (paid.trans room)

#print axioms run_pair
end ConcreteF.Windows.Regular

