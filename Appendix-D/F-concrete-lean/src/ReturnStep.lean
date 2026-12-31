import ReturnConstant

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

open ConcreteF.SecondChart (Good Bdd gT sec)
variable {a y c : Pt Ground} {j : ℕ}

theorem side_step (K : Size) (core : Core T)
    (ax : Signed.Scales act D) (comm : ∀ u v, Commute (Row.motion 1 u) (act v))
    (big : primeP ≤ p) (early : p+2 ≤ u) (ub : u ≤ b) (later : planeCost b ≤ w)
    (high : primeP ≤ s) (low : E s ≤ w)
    (sub : ∀ i, A i → Cert (plane p) (T.colors i))
    (nn : 0 ≤ ρ) (pr : ρ ≤ 2*loss (planeCost b))
    (inp : Positive.Family T f (Signed.targets (Row.motion 1) D (sites s)
      (loss w) (rise K (j+280) w) w) ρ)
    (cf : mass T.wt (emptyAt T A f (planeLevel u)) ≤ α)
    (room : rise K (j+280) w ≤ actionDepth)
    (full : ∃ r, w ≤ r ∧ rise K (j+1) r ≤ rise K (j+280) w ∧
      ∃ g : T.Point → ℝ, UnitVector T g ∧
        Across T g act (sites r) (loss r) (rise K (j+1) r) (2*loss (planeCost b)) ∧
        mass T.wt (fun i => A i ∧ atCore T g i < planeLevel u) ≤ 3*loss u) :
    ∃ l, w ≤ l ∧ rise K j l ≤ rise K (j+280) w ∧
      Nonempty (PairSupply T A act D 1 s l (rise K j l) (planeOut u)
        (α+3*loss u+loss u) (loss b)) := by
  obtain ⟨r,wr,cap,g,hg,move,miss⟩ := full
  have a : H 0 (rise K j) r ≤ rise K (j+1) r := rise_next K (Nat.zero_le _) r
  have fit := ((rise K (j+1)).grows _).trans (cap.trans room)
  have z : isSection (1:RatFunc Ground) := ⟨0,1,by simp [RationalSections.LabelHeight.lin]⟩
  have wp := primeP_prime.pos.trans_le (high.trans ((E.grows _).trans low))
  obtain ⟨l,rl,kl,out⟩ := carry_axis (rise K j) core ax comm one_ne_zero z (opSet_one _ _)
    big early ub (later.trans wr) fit high low wr sub nn pr
    (Positive.Family.relax T inp nn le_rfl (fun _ => Finset.union_subset_union
      (Signed.add_mono _ _ (a.trans cap) wp le_rfl)
      (Signed.extMul_mono (a.trans cap)))) cf hg
    (move.weaken (Finset.Subset.refl _) le_rfl a le_rfl) miss
  exact ⟨l,wr.trans rl,kl.trans (a.trans cap),out⟩

#print axioms side_step
end ConcreteF.Windows.Regular
