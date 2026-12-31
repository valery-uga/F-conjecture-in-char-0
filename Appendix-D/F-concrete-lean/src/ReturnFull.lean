import ReturnStep

/-! The second localized direction keeps the same constant-motion tests. -/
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

theorem side_full (core : ChartCore T) (big : primeP ≤ p) (early : p+18 ≤ u)
    (ub : u ≤ b) (later : planeCost b ≤ w)
    (h : Good a y c) (ha : Bdd omegaK p a) (hy : Bdd omegaK p y) (hc : Bdd omegaK p c)
    (sub : ∀ i, A i → LinearChild.shared T p (gT h) i)
    (choice : act = baseShift ∨ act = Row.motion (RatFunc.X^2))
    (room : rise K (j+280) w ≤ actionDepth) :
    ∃ r, w ≤ r ∧ rise K (j+1) r ≤ rise K (j+280) w ∧
      ∃ g : T.Point → ℝ, UnitVector T g ∧
        Across T g act (sites r) (loss r) (rise K (j+1) r) (2*loss (planeCost b)) ∧
        mass T.wt (fun i => A i ∧ atCore T g i < planeLevel u) ≤ 3*loss u := by
  have pu : p ≤ u := by omega
  have hi := big.trans pu
  have p0 : primeP ≤ planeCost b := (hi.trans ub).trans ((jump 155).grows _)
  have uw := ub.trans (((jump 155).grows _).trans later)
  have e := WordEst.inv_mono (p100 p0) later
  rcases choice with rfl|rfl
  · have cost : H 8 (rise K (j+1)) w ≤ rise K (j+280) w :=
      ((H 8).mono (rise_order K (by omega : j+1 ≤ j+10)) w).trans
        ((rise_next K (by omega : 8 ≤ j+10) w).trans (rise_order K (by omega) _))
    obtain ⟨r,wr,kr,g,hg,dg,cov⟩ := base_window core.core big pu uw
      (rise K (j+1)) le_rfl (top hi) e (top p0) (cost.trans room)
    have rate : loss (planeCost b) ≤ 2*loss (planeCost b) := by linarith only [pos p0]
    have lev : planeLevel u ≤ (E u:ℝ)⁻¹ := (plane_values hi).2.1.trans
      (WordEst.inv_mono (p100 (hi.trans (E.grows _))) (E_le_jump _ _))
    refine ⟨r,wr,kr.trans cost,g,hg,dg.weaken (Finset.Subset.refl _) le_rfl le_rfl rate,?_⟩
    exact (mass_mono T.wt_nn (fun i t => ⟨(sub i t.1).1,t.2.trans_le lev⟩)).trans
      (cov.trans (by linarith only [pos hi]))
  · have cost := rise_order K (by omega : j+1+270 ≤ j+280) w
    obtain ⟨r,wr,kr,g,hg,dg,cov⟩ := LinearChild.square_shift_tail K core (j+1)
      big early uw e (top p0) h ha hy hc 0 (by rw [map_zero]; exact opSet_zero _ _) (cost.trans room)
    rw [map_zero,sub_zero] at dg
    have lev : planeLevel u ≤ LinearChild.dualLevel u :=
      WordEst.inv_mono (p100 (hi.trans ((jump 111).grows _)))
        ((jump_order (by decide : 111 ≤ 130) u).trans ((jump 3).grows _))
    exact ⟨r,wr,kr.trans cost,g,hg,dg,
      (mass_mono T.wt_nn (fun i t => ⟨sub i t.1,t.2.trans_le lev⟩)).trans cov⟩

#print axioms side_full
end ConcreteF.Windows.Regular
