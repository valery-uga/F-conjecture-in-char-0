import TailRowLocal

/-! Continuation version of TagJoinPrice. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open ConcreteF.TriEnergy.Signed (Places workError workPrecision clipSize stages)
open ConcreteF.TriEnergy.Residual.FixedField (sites million)
open ConcreteF.Windows
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.JointWindow
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {h : RatFunc Ground} {τ δ η : ℝ} {d s t r j : ℕ}
    {f g : ↥(sites s) → T.Point → ℝ} {Y : ↥(sites s) → Finset (Posn Ground)}

theorem cost_add_tail {n : ℕ} (big : primeP ≤ r) (len : n ≤ r) :
    cost (rise K j (E (E r))) n ≤ rise K (j+5) r := by
  have upper : rise K j (E (E r)) ≤ rise K (j+3) r :=
    ((rise K j).mono (Price.budget (E_le_jump 0 r))).trans (rise_after K (by omega) (by omega))
  have a := (rise K (j+3)).grows r
  refine le_trans ?_ ((RayStage.fit ((Regular.p100 big).trans a)).trans
    ((P_le_jump 0 _).trans (rise_before K (by omega) (by omega))))
  unfold cost
  omega

theorem join_at_tail (j : ℕ) (big : primeP ≤ t) (late : E t ≤ r)
    (ht : LinearChild.loss t ≤ τ) (ht1 : τ ≤ 1)
    (hd : LinearChild.loss t ≤ δ) (hd1 : δ ≤ 1) (he : LinearChild.loss t ≤ η)
    (hf : Family T f Y (LinearChild.loss (E t)))
    (hg : Family T g (singles (Row.motion h) (sites s) (rise K (j+5) r) r)
      (LinearChild.loss (E t)))
    (comm : ∀ i, ∀ y ∈ Y i, ∀ a, Commute y (Row.motion h a)) :
    ∃ b : ↥(sites s) → T.Point → ℝ,
      Family T b (fun i => singles (Row.motion h) (sites s) (rise K j (E (E r))) (E (E r)) i ∪ Y i) η ∧
      (∑ i, mass T.wt (clipEvent T (f i) (g i) (b i) τ (clipSize τ δ))) ≤ δ/16 := by
  have a := (LinearChild.pos big).trans_le ht
  have b := (LinearChild.pos big).trans_le hd
  have e := (LinearChild.pos big).trans_le he
  have hi := big.trans ((E.grows _).trans late)
  have v := LinearChild.pos (hi.trans (E.grows _))
  have h1 := LinearChild.top big
  have hh := million big
  have hu := separationError_pos (Signed.level_bounds a ht1 b hd1).1
    (by positivity : 0 < δ/10^6) zero_lt_one
  obtain ⟨rt,pos,one,_,sm,_⟩ := Signed.cut_rates a ht1 b hd1 hu e
  let n := stages (workError τ δ 1 η)
  have len : n ≤ r := (Signed.stages_le_pow hh ht hd h1 he).trans
    ((Row.Sc.pow_le_P (Regular.p100 big) (by decide)).trans ((Budget.ground_le_E _).trans late))
  have eps : LinearChild.loss (E t) ≤ workPrecision τ δ 1 η := by
    have pr : (0:ℝ) < t := Nat.cast_pos.mpr (primeP_prime.pos.trans_le big)
    refine le_trans ?_ (Signed.precision_lower hh ht hd h1 he)
    apply inv_anti₀ (pow_pos pr _)
    exact_mod_cast (Row.Sc.pow_le_P (Regular.p100 big) (by decide : 103 ≤ 125)).trans (Budget.ground_le_E _)
  have l := LinearChild.pos (big.trans (E.grows _))
  have dr := eps.trans sm
  have first : LinearChild.loss (E t) ≤ (workError τ δ 1 η)^2 := by
    exact dr.trans (div_le_self (sq_nonneg _) (by norm_num))
  have second := first.trans (pow_le_of_le_one pos.le one (by decide : (2:ℕ) ≠ 0))
  have g' : Family T g (fun i : ↥(sites s) =>
      (Signed.addWin {i.val} (E r:ℝ)⁻¹ (cost (rise K j (E (E r))) n)).image (Row.motion h))
      (LinearChild.loss (E t)) := by
    refine Family.relax T hg l.le le_rfl ?_
    intro i y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨mem,w⟩ := Signed.mem_addWin.mp hv
    exact (placeShifts_mem _ _).mpr ⟨v,opSet_mono _ (cost_add_tail K hi len) mem,
      fun q hq => (w q hq).trans (WordEst.inv_mono (Regular.p100 hi) (E.grows _)),rfl⟩
  obtain ⟨z,out⟩ := join_add v pos one (Signed.stages_bound pos) hf g' l.le first l.le a
    (zero_lt_one.trans_le rt.hL) comm
  have rate : 7*workError τ δ 1 η ≤ η :=
    (mul_le_mul_of_nonneg_right (by norm_num : (7:ℝ) ≤ 20) pos.le).trans rt.final
  refine ⟨z,Family.relax T (Matching.Joined.union T out pos.le)
    (mul_nonneg (by norm_num) pos.le) rate ?_,out.covered.trans
    (Matching.joint_loss a rt.hL rt.many rt.small (second.trans (by unfold workError Signed.cutError; linarith only [pos])))⟩
  intro i
  refine Finset.union_subset_union ?_ (Finset.Subset.refl _)
  intro y hy
  obtain ⟨q,mem,w,rfl⟩ := (placeShifts_mem _ _).mp hy
  exact Finset.mem_image.mpr ⟨q,Signed.mem_addWin.mpr ⟨mem,
    fun l hl => (w l hl).trans (narrow_add hi len)⟩,rfl⟩


#print axioms join_at_tail
end ConcreteF.JointWindow
