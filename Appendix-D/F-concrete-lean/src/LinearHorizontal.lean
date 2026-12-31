import LinearLast

/-!
# A horizontal translation test supplied by one chart

Use a bound on the last oblique side to supply an actual
Table.HorizontalAt, including the depth of every translated mark
and the precise square of the requested loss in the sample count.
-/
open scoped Classical
open ExplicitCurve (H E P)
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.Windows ConcreteF.TriEnergy
open ConcreteF.Child (reps rate)
open ConcreteF.JointWindow (Across UnitVector)
open ConcreteF.TriEnergy.Residual.FixedField (sites width)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1350000
set_option maxRecDepth 4550
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {m : Posn Ground} {p x D n u : ℕ} {β : ℝ} {F : T.Active → Prop}

theorem reach (u : ℕ) : H 8 (jump 2) (E (E u)) ≤ jump 12 u := by
  have f (x) : H 8 (jump 2) x ≤ jump 11 x :=
    ((H 8).mono (jump_order (by decide : 2 ≤ 10)) _).trans (Support.higher (by decide) _)
  exact (f _).trans (((jump 11).mono (Price.budget (E_le_jump 0 _))).trans
    (jump_comp (by decide) (by decide)))

theorem actual (core : Core T) (big : primeP ≤ u) (hm : small omegaK u m)
    (l : loss u ≤ β) (_one : β ≤ 1)
    (ready : mass T.wt (fun i => F i ∧ seen {m 0,m 1,m X} (T.colors i) ∧
      ¬Cert (plane u) (T.colors i ∘ m)) ≤ β/2)
    (half : loss u ≤ β/2) (sq : loss u ≤ β^2)
    (room : jump 12 u+3 ≤ n) (paid : n ≤ actionDepth) :
    T.HorizontalAt F β (m 0) (m 1-m 0) (m X-m 0) (opSet omegaK n) := by
  have low := Regular.p100 big
  have hi := big.trans (E.grows _)
  have e := WordEst.inv_mono low (E.grows _)
  have large := Regular.p100 hi
  have le := (E.grows u).trans (E.grows _)
  have a := (Regular.Rate.small hi e).multiply (Regular.Rate.small hi (le_refl _))
  have b := a.by_num 4 (by norm_num : (4:ℝ) = ((4:ℕ):ℝ)) (by decide) (by omega)
  have el : loss (E (E u)) ≤ rate (loss u) (loss (E u)) := b.lower (by omega)
  have top : rate (loss u) (loss (E u)) ≤ 1 := div_le_one_of_le₀
    ((mul_le_one₀ (top big) (pos hi).le (top hi)).trans (by norm_num)) (by norm_num)
  have cost := (reach u).trans ((Nat.le_add_right _ 3).trans (room.trans paid))
  obtain ⟨r,lowr,price,g,unit,move,miss⟩ := window core big le hm (jump 2) le_rfl
    (LinearChild.top big) el top cost
  have h := move.weaken (Finset.Subset.refl _) (Second.width_step (big.trans (le.trans lowr)))
    (show E r+1 ≤ jump 2 r from (Nat.add_le_add (E_le_jump 0 _) (by decide : 1 ≤ 9)).trans
      (RayStage.prep (large.trans ((E.grows _).trans lowr)) (by decide))) le_rfl
  have few := Child.reps_cost hi (Regular.Rate.small hi e) (Regular.Rate.small hi (le_refl ((E u:ℝ)⁻¹)))
  have hr := big.trans (le.trans lowr)
  obtain ⟨s,inj,ms⟩ := Child.samples_add hr (Child.samples_cap r) (Child.samples_width hr)
    ((few.pay (by omega)).trans (lowr.trans (P.grows _)))
  let σ := loss (E u)
  have pp : 0 < σ := pos hi
  have ep := pos big
  have cap : E r+1 ≤ jump 12 u :=
    ((Nat.add_le_add (E_le_jump 0 _) (by decide : 1 ≤ 9)).trans
      (RayStage.prep (Regular.p100 hr) (by decide : 0 < 2))).trans (price.trans (reach u))
  refine ⟨σ,g,_,s,pp,unit.finite,?_,?_,inj,?_,?_,?_⟩
  · rw [←rootNorm_sq]
    exact pow_le_one₀ (rootNorm_nn _ _) unit.norm
  · have size : 16/(loss u*σ^2) ≤ (reps (loss u) σ:ℝ) := Nat.le_ceil _
    have m := (div_le_iff₀ (by positivity : 0 < loss u*σ^2)).mp size
    refine m.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left sq (sq_nonneg _)
  · intro i j _
    have a1 : u+5 ≤ E r := (Nat.add_le_add le_rfl (by decide : 5 ≤ 9)).trans
      ((SecondChart.plus_nine low).trans ((Budget.ground_le_E _).trans (E.mono (le.trans lowr))))
    have m0 := opSet_mono _ a1 (hm.act (opSet_zero _ 1))
    have m1 := opSet_mono _ a1 (hm.act (opSet_one _ 1))
    rw [map_sub]
    exact opSet_mono _ ((Nat.add_le_add_right cap 3).trans room)
      (opSet_add (opSet_mono _ (by omega) m0)
        (opSet_mul (opSet_sub (Signed.mem_addWin.mp (ms i)).1 (Signed.mem_addWin.mp (ms j)).1)
          (opSet_sub (opSet_mono _ (Nat.le_succ _) m1) (opSet_mono _ (Nat.le_succ _) m0))))
  · intro i
    refine (h _ (ms i)).trans ?_
    rw [rate,mul_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l pp.le) (by norm_num)
  refine (mass_mono T.wt_nn ?_).trans
    ((mass_or T.wt_nn ready (miss.trans half)).trans_eq (by ring))
  rintro i ⟨yes,hit,z⟩
  rw [add_sub_cancel,add_sub_cancel] at hit
  by_cases ca : Cert (plane u) (T.colors i ∘ m)
  · exact .inr ⟨ca,z⟩
  exact .inl ⟨yes,hit,ca⟩

#print axioms actual
end ConcreteF.LinearChild
