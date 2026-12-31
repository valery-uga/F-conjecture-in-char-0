import TailAxesRates

/-! Continuation version of TagRowSetup. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (atCore moveConst targets workPrecision workError)
open ConcreteF.JointWindow (UnitVector Across)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {p u b : ℕ} {α η : ℝ}

theorem ordered_tail (j : ℕ) (core : Core T) (big : primeP ≤ p) (lo : p ≤ u) (le : u ≤ b)
    (la : (u:ℝ)⁻¹ ≤ α) (ha : α ≤ 1) (he : (b:ℝ)⁻¹ ≤ η)
    (room : rise K (j+8) b ≤ actionDepth) :
    ∃ o : Offer T (rise K j) p (rise K (j+8) b) α (mark u) η, b ≤ o.s ∧ ∀ i, o.w i = o.w 0 := by
  have high := (big.trans lo).trans le
  have cap := (rise_later K j (overhead b)).trans
    (((rise K (j+7)).mono (price high)).trans (rise_after K (by omega) (by omega : 5 < j+8)))
  obtain ⟨a,early,same⟩ := uniform_offer (order_ready big lo le la ha he) core (rise K j) (cap.trans room)
  exact ⟨a.raise cap,(E.grows _).trans early,same⟩

structure RowSetupTail (T : Table Ground) (j p u b : ℕ) (α η : ℝ) where
  s : ℕ
  big : primeP ≤ s
  w : ℕ
  low : E s ≤ w
  start : baseFee b ≤ w
  cap : rise K (j+11) w ≤ rise K (j+40) b
  f : Fin 2 → ↥(sites s) → T.Point → ℝ
  cover : mass T.wt (fun l => childAt T p l ∧ ¬∃ i v, baseLevel u ≤ atCore T (f i v) l) ≤ 4*α
  family : ∀ i, Positive.Family T (f i) (targets moveConst (Tree.pairAction Ground i)
    (sites s) (cutWindow s) (rise K (j+11) w) w) (baseDrift b)

theorem start_rows_tail (j : ℕ) (core : Core T) (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b)
    (la : LinearChild.loss u ≤ α) (ha : α ≤ 1)
    (room : rise K (j+40) b ≤ actionDepth) :
    Nonempty (RowSetupTail K T j p u b α η) := by
  have paid : rise K (j+11+8) (baseFee b) ≤ rise K (j+40) b :=
    rise_after K (by omega) (by omega)
  obtain ⟨a,lo,same⟩ := ordered_tail K (j+11) core big le
    (later.trans ((jump 20).grows _)) la ha le_rfl (paid.trans room)
  have bound := (base_level_bound (big.trans le) la ha).1
  refine ⟨⟨a.s,a.big,a.w 0,a.earlier 0,lo.trans ((E.grows _).trans (a.earlier 0)),
    (a.cost 0).trans paid,a.y,?_,?_⟩⟩
  · exact (mass_mono T.wt_nn (fun _ h =>
      ⟨h.1,fun ⟨i,v,g⟩ => h.2 ⟨i,v,bound.trans g⟩⟩)).trans a.cover
  intro i
  have h := a.family i
  unfold tests at h
  rw [same i] at h
  exact h

variable {j : ℕ} (a : RowSetupTail K T j p u b α η)

theorem RowSetupTail.expand (core : Core T) (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b)
    (la : LinearChild.loss u ≤ α) (ha : α ≤ 1) (he : LinearChild.loss b ≤ η)
    (room : rise K (j+40) b ≤ actionDepth) :
    ∃ r, a.w ≤ r ∧ rise K (j+8) r ≤ rise K (j+40) b ∧
      ∃ g : T.Point → ℝ, mass T.wt (fun l => Cert (plane p) (T.colors l) ∧
        g (row T T.core l) < (E u:ℝ)⁻¹) ≤ α ∧ ∀ i, ∃ y : ↥(sites a.s) → T.Point → ℝ,
      Positive.Family T y (rowTests a.s r (rise K (j+8) r) i) (2*η) ∧
      mass T.wt (missed T p (a.f i) g y (baseLevel u) α) < α := by
  have hi := big.trans le
  have high := hi.trans later
  have large := high.trans ((jump 20).grows b)
  have bw := ((jump 20).grows b).trans a.start
  have price := nested_cost_tail K j a.w
  have fit := price.trans (a.cap.trans room)
  have low := WordEst.inv_mono (p100 large) a.start
  obtain ⟨r,wr,kr,g,hg,dg,cov⟩ := base_window core big le (later.trans bw)
    (bothCost (rise K (j+8))) la ha low (LinearChild.top large) fit
  obtain ⟨sz,prec,rate⟩ := base_charge hi later la he
  have paid := kr.trans price
  have hη := (WordEst.inv_mono (p100 high) (bw.trans wr)).trans he
  have q : p+2 ≤ stage u := (Nat.add_le_add le (by decide : 2 ≤ 9)).trans
    ((SecondChart.plus_nine (p100 hi)).trans (P_le_jump _ _))
  have up : baseLevel u ≤ 1 := (base_level_bound hi la ha).2.2
  have small := (WordEst.inv_mono (p100 hi) ((jump 3).grows u)).trans la
  have wp := primeP_prime.pos.trans_le large
  have dr : baseDrift b ≤ 2*workError (baseLevel u) α (starRate (stage u)) η :=
    rate.trans (by linarith only [rate,show 0 < baseDrift b from LinearChild.pos large])
  obtain ⟨z,rz,kz,out⟩ := two_axes (rise K (j+8)) core (hi.trans ((jump 3).grows _)) q
    (sz.trans (a.start.trans wr)) (paid.trans (a.cap.trans room)) a.big a.low wr le_rfl up
    small ha hη (f := a.f)
    (fun i => Positive.Family.relax T (a.family i) (LinearChild.pos large).le prec
      (fun _ => Finset.union_subset_union (Signed.add_mono _ _ paid (wp.trans_le a.start) le_rfl)
        (Signed.extMul_mono paid))) hg (dg.weaken (Finset.Subset.refl _) le_rfl le_rfl dr)
  exact ⟨z,wr.trans rz,kz.trans (paid.trans a.cap),g,cov,out⟩


#print axioms RowSetupTail.expand
end ConcreteF.Windows.Regular
