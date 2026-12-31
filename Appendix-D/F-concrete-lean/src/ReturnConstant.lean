import ReturnCarry

/-! The second localized direction keeps the same constant-motion tests. -/
open scoped Classical
open RationalSections.LabelHeight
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

theorem constant_step (core : Core T)
    (ax : Signed.Scales (Row.motion 1) D)
    (nz : z ≠ 0) (lin : isSection z) (dir : z ∈ opSet omegaK (stage (planeSeed u)))
    (big : primeP ≤ p) (early : p+2 ≤ u) (ub : u ≤ b) (later : planeCost b ≤ w)
    (high : primeP ≤ s) (low : E s ≤ w)
    (sub : ∀ i, A i → Cert (plane p) (T.colors i))
    (nn : 0 ≤ ρ) (pr : ρ ≤ 2*loss (planeCost b))
    (inp : Positive.Family T f (Signed.targets (Row.motion z) D (sites s)
      (loss w) (rise K (j+121) w) w) ρ)
    (cf : mass T.wt (emptyAt T A f (planeLevel u)) ≤ α)
    (room : rise K (j+121) w ≤ actionDepth) :
    ∃ l, w ≤ l ∧ rise K j l ≤ rise K (j+121) w ∧
      Nonempty (PairSupply T A (Row.motion 1) D z s l (rise K j l) (planeOut u)
        (α+loss u+loss u) (loss b)) := by
  have pu := (Nat.le_add_right _ _).trans early
  have hi := big.trans pu
  have p0 : primeP ≤ planeCost b := (hi.trans ub).trans ((jump 155).grows _)
  have uw := ub.trans (((jump 155).grows _).trans later)
  have e := WordEst.inv_mono (p100 p0) later
  have one : isSection (1:RatFunc Ground) := ⟨0,1,by simp [RationalSections.LabelHeight.lin]⟩
  obtain ⟨r,wr,cap,g,hg,move,miss⟩ := LinearChild.translation_tail K core (j+1) big pu uw
    le_rfl e (top p0) one (opSet_one _ _) room
  have fit := ((rise K (j+1)).grows _).trans (cap.trans room)
  have a : H 0 (rise K j) r ≤ rise K (j+1) r := rise_next K (Nat.zero_le _) r
  have l := (plane_values hi).2.1
  have cost : mass T.wt (fun i => A i ∧ atCore T g i < planeLevel u) ≤ loss u :=
    (mass_mono T.wt_nn (fun i h => ⟨sub i h.1,h.2.trans_le l⟩)).trans miss
  have widen := a.trans cap
  have rate : loss (planeCost b) ≤ 2*loss (planeCost b) := by linarith only [pos p0]
  obtain ⟨l,rl,kl,out⟩ := carry_axis (rise K j) core ax (JointWindow.shift_commute _ _)
    nz lin dir big early ub (later.trans wr) fit high low wr sub nn pr
    (Positive.Family.relax T inp nn le_rfl (fun _ => Finset.union_subset_union
      (Signed.add_mono _ _ widen (primeP_prime.pos.trans_le (p0.trans later)) le_rfl)
      (Signed.extMul_mono widen))) cf hg
    (move.weaken (Finset.Subset.refl _) le_rfl a rate) cost
  exact ⟨l,wr.trans rl,kl.trans widen,out⟩

#print axioms constant_step
end ConcreteF.Windows.Regular
