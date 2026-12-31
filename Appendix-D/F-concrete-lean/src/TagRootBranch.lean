import TagAllRegular

/-! Retain the scalar control after transferring the first (constant) direction. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites starRate frameSize million)
open ConcreteF.LinearChild (loss top pos)
open ConcreteF.SecondChart (Good Bdd gT sec)
open ConcreteF.Pencil (frame frameRow)
open ConcreteF.TwoCenter (dilation)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1250000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {u b p n r : ℕ} {η : ℝ} {m : Posn Ground}
  {x y z : Pt Ground} {h : RatFunc Ground} {B : T.Active → Prop}

def rooted (T : Table Ground) (B : T.Active → Prop) (p : RatFunc Ground) (s w n : ℕ) (τ δ η : ℝ) :=
  ∃ f : ↥(sites s) → T.Point → ℝ,
    Positive.Family T f (Signed.targets (Row.motion 1) (dilation p) (sites s) (loss w) n w) η ∧
    mass T.wt (emptyAt T B f τ) ≤ δ

theorem root_branch (core : Envelope T) (sm : small omegaK actionDepth m)
    (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b) (np : n+7 ≤ p)
    (a : Good x y z) (hx : Bdd omegaK n x) (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    (sub : ∀ i, B i → Cert (plane p) (T.colors i))
    (inside : ∀ i, B i → bothAt (frame T m) p (gT a) (frameRow T m i))
    (he : loss b ≤ η) :
    ∀ (K : Size) (d : ℕ), b ≤ d → H 1100 K d ≤ actionDepth →
      ∃ s w, d ≤ s ∧ E s ≤ w ∧ K w ≤ H 1100 K d ∧
        rooted T B (m (sec y)) s w (K w) (planeOut u) (43*loss u) η := by
  have lin : isSection (1:RatFunc Ground) := ⟨0,1,by simp [RationalSections.LabelHeight.lin]⟩
  have dir : (1:RatFunc Ground) ∈ opSet omegaK u := opSet_one _ _
  intro K d bd room
  have next := later.trans bd
  have hi := big.trans le
  have high := hi.trans next
  have fee := (WordEst.inv_mono (p100 (hi.trans later)) bd).trans he
  obtain ⟨r,ar,kr,f,hf,cover⟩ := scalar_source K core sm big le next np a hx hy hz inside room
  have br := ((jump 155).grows _).trans ar
  have start := br.trans ((E.grows _).trans (E.grows _))
  have hr := high.trans br
  have top' := top (high.trans ((jump 155).grows d))
  have fit : rise K (1+120) (E (E r)) ≤ H 1100 K d :=
    (rise_order K (by decide : 1+120 ≤ 130) _).trans kr
  have lp := WordEst.inv_mono (p100 (high.trans ((jump 155).grows d)))
    (ar.trans ((E.grows _).trans (E.grows _)))
  obtain ⟨s,es,ks,g,hg,dg,miss⟩ := LinearChild.translation_tail K core.charts.core 1
    big le (next.trans start) le_rfl lp top' lin dir (fit.trans room)
  have pay : H 0 K s ≤ rise K 1 s := by
    rw [rise_eq]; exact ExplicitCurve.levels_mono (by decide) _ _
  have left := pay.trans (ks.trans (rise_order K (by decide : 121 ≤ 130) _))
  have ds := start.trans es
  obtain ⟨fr,prec,rate⟩ := plane_payment hi next fee
  have seed := ((jump 130).grows u).trans ((jump 3).grows (planeSeed u))
  have early : p+2 ≤ stage (planeSeed u) :=
    (Nat.add_le_add le (by decide : 2 ≤ 9)).trans
      ((SecondChart.plus_nine (p100 hi)).trans ((P_le_jump 130 _).trans ((jump 3).grows _)))
  have pc := ar.trans (((E.grows _).trans (E.grows _)).trans es)
  obtain ⟨a1,a2,a3,a4⟩ := plane_values hi
  have nn : 0 ≤ 2*loss (planeCost d) := mul_nonneg (by norm_num)
    (pos (high.trans ((jump 155).grows d))).le
  obtain ⟨v,sv,kv,ys,fy,ex⟩ := scalar_add K core.charts.core (hi.trans seed) early
    (fr.trans pc) (((H 0 K).grows _).trans (left.trans (kr.trans room))) hr
    (E.grows _) es le_rfl a3 (WordEst.inv_mono (p100 hi) seed) (top hi)
    ((WordEst.inv_mono (p100 high) ds).trans fee) one_ne_zero lin (opSet_mono _ seed dir) nn prec
    (Positive.Family.relax T hf nn le_rfl (scalar_narrow (hr.trans ((E.grows _).trans (E.grows _))) le_rfl left))
    hg (dg.weaken (Finset.Subset.refl _) le_rfl pay (rate.trans
      (le_mul_of_one_le_left ((pos (high.trans ((jump 155).grows d))).le.trans rate) (by norm_num))))
  have small := (pos (hi.trans later)).trans_le he
  have vw : E (E r) ≤ v := es.trans sv
  refine ⟨r,v,br,(E.grows _).trans vw,kv.trans (left.trans kr),ys,
    Positive.Family.relax T fy small.le le_rfl ?_,?_⟩
  · intro i
    apply Finset.union_subset_union (Finset.Subset.refl _)
    exact scalar_narrow (D:=dilation (m (sec y))) (hr.trans ((E.grows _).trans (E.grows _))) vw le_rfl i
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn cover
    (mass_or T.wt_nn miss ex.le)).trans_eq (by unfold loss; ring))
  rintro i ⟨on,no⟩
  by_cases hit : ∃ k, scalarLevel u ≤ Signed.atCore T (f k) i
  · obtain ⟨k,hk⟩ := hit
    rcases lt_or_ge (Signed.atCore T g i) (loss (jump 110 u)) with bad|good
    · exact .inr (.inl ⟨sub i on,bad⟩)
    exact .inr (.inr ⟨sub i on,⟨k,a1.trans hk⟩,a2.trans good,fun ⟨l,z⟩ => no ⟨l,a4.trans z⟩⟩)
  exact .inl ⟨on,hit⟩

#print axioms root_branch
end ConcreteF.Windows.Regular
