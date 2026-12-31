import TagPlaneCost

/-! From a regular child and grandchild to localized translation in the original plane. -/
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

theorem scalar_source (K : Size) (core : Envelope T) (sm : small omegaK actionDepth m)
    (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b) (np : n+7 ≤ p)
    (a : Good x y z) (hx : Bdd omegaK n x) (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    (inside : ∀ i, B i → bothAt (frame T m) p (gT a) (frameRow T m i))
    (room : H 1100 K b ≤ actionDepth) :
    ∃ r, planeCost b ≤ r ∧ rise K 130 (E (E r)) ≤ H 1100 K b ∧
      ∃ f : ↥(sites r) → T.Point → ℝ,
      Positive.Family T f (scalarsAt (dilation (m (sec y))) r (E (E r)) (rise K 130 (E (E r))))
        (2*loss (planeCost b)) ∧ mass T.wt (emptyAt T B f (scalarLevel u)) ≤ 41*loss u := by
  have paid : rise K (130+850) (planeCost b) ≤ H 1100 K b :=
    (rise_after K (by decide : 130+850 < 1100) (by decide : 155 < 1100)).trans_eq
      (by rw [rise_eq])
  obtain ⟨r,ar,kr,v,hv,cover⟩ := scalar_on_pair_tail K (core.in_chart sm) 130 big le
    (later.trans ((jump 155).grows b)) np a hx hy hz le_rfl (paid.trans room)
  refine ⟨r,ar,kr.trans paid,fromFrame T m v,frame_family hv ?_,(frame_coverage inside).trans cover⟩
  intro i q hq
  obtain ⟨r,mr,wr,rfl⟩ := Signed.extMul_mem.mp hq
  exact ⟨_,Signed.extMul_mem.mpr ⟨r,mr,wr,rfl⟩,arbitrary_center sm _ _⟩

theorem plane_branch (core : Envelope T) (sm : small omegaK actionDepth m)
    (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b) (np : n+7 ≤ p)
    (a : Good x y z) (hx : Bdd omegaK n x) (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    (sub : ∀ i, B i → Cert (plane p) (T.colors i))
    (inside : ∀ i, B i → bothAt (frame T m) p (gT a) (frameRow T m i))
    (nz : h ≠ 0) (lin : isSection h) (dir : h ∈ opSet omegaK u)
    (he : loss b ≤ η) :
    Delayed T B h 1100 b (planeOut u) (43*loss u) η := by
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
  obtain ⟨v,sv,kv,y,fy,ex⟩ := scalar_add K core.charts.core (hi.trans seed) early
    (fr.trans pc) (((H 0 K).grows _).trans (left.trans (kr.trans room))) hr
    (E.grows _) es le_rfl a3 (WordEst.inv_mono (p100 hi) seed) (top hi)
    ((WordEst.inv_mono (p100 high) ds).trans fee) nz lin (opSet_mono _ seed dir) nn prec
    (Positive.Family.relax T hf nn le_rfl (scalar_narrow (hr.trans ((E.grows _).trans (E.grows _))) le_rfl left))
    hg (dg.weaken (Finset.Subset.refl _) le_rfl pay (rate.trans
      (le_mul_of_one_le_left ((pos (high.trans ((jump 155).grows d))).le.trans rate) (by norm_num))))
  have small := (pos (hi.trans later)).trans_le he
  have direct : placed T h r (K v) v η y :=
    Positive.Family.relax T fy small.le le_rfl (fun _ => Finset.subset_union_left)
  refine ⟨v,ds.trans sv,kv.trans (left.trans kr),_,direct.lift
    (((E.grows r).trans (E.grows _)).trans (es.trans sv))
    (primeP_prime.pos.trans_le (high.trans (ds.trans sv))) le_rfl le_rfl,?_⟩
  refine pad_cover _ (fun _ i => i) a4 ?_
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn cover
    (mass_or T.wt_nn miss ex.le)).trans_eq (by unfold loss; ring))
  rintro i ⟨on,no⟩
  by_cases hit : ∃ k, scalarLevel u ≤ Signed.atCore T (f k) i
  · obtain ⟨k,hk⟩ := hit
    rcases lt_or_ge (Signed.atCore T g i) (loss (jump 110 u)) with bad|good
    · exact .inr (.inl ⟨sub i on,bad⟩)
    exact .inr (.inr ⟨sub i on,⟨k,a1.trans hk⟩,a2.trans good,no⟩)
  exact .inl ⟨on,hit⟩

#print axioms plane_branch
end ConcreteF.Windows.Regular
