import GroupJoin

/-! A geometric sequence of radii for joins by a normal subgroup.
Each conjugation may enlarge coefficients by a factor of 100. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open ConcreteF.TriEnergy.Signed (workError workPrecision clipSize stages)
open ConcreteF.TriEnergy.Residual.FixedField (sites million)
open ConcreteF.Windows
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.JointWindow
variable {K : ExplicitCurve.Size}
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {I : Type} [Fintype I] {d r j N : ℕ}
variable {f g : I → T.Point → ℝ} {Y : I → Finset (Posn Ground)} {τ L e u v : ℝ}

variable {t : ℕ} {δ η : ℝ}

theorem Layers.combine (a : Layers I Y (rise K j (E (E r))))
    (big : primeP ≤ t) (late : E t ≤ r)
    (ht : LinearChild.loss t ≤ τ) (ht1 : τ ≤ 1)
    (hd : LinearChild.loss t ≤ δ) (hd1 : δ ≤ 1) (he : LinearChild.loss t ≤ η)
    (hf : Family T f Y (LinearChild.loss (E t)))
    (hg : Family T g (fun i => a.sets i (rise K (j+5) r) (r:ℝ)⁻¹)
      (LinearChild.loss (E t))) :
    ∃ b : I → T.Point → ℝ,
      Family T b (fun i => a.sets i (rise K j (E (E r))) (E (E r):ℝ)⁻¹ ∪ Y i) η ∧
      (∑ i, mass T.wt (clipEvent T (f i) (g i) (b i) τ (clipSize τ δ))) ≤ δ/16 := by
  have ap := (LinearChild.pos big).trans_le ht
  have b := (LinearChild.pos big).trans_le hd
  have e := (LinearChild.pos big).trans_le he
  have hi := big.trans ((E.grows _).trans late)
  have h1 := LinearChild.top big
  have hh := million big
  have hu := separationError_pos (Signed.level_bounds ap ht1 b hd1).1
    (by positivity : 0 < δ/10^6) zero_lt_one
  obtain ⟨rt,pos,one,_,sm,_⟩ := Signed.cut_rates ap ht1 b hd1 hu e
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
  have pr := primeP_prime.pos.trans_le hi
  have g' : Family T g (fun i => a.sets i (rise K j (E (E r))+16*n) (r:ℝ)⁻¹)
      (LinearChild.loss (E t)) :=
    Family.relax T hg l.le le_rfl (fun i => a.mono i (layer_cost (K:=K) hi len) le_rfl)
  obtain ⟨z,out⟩ := a.join pr pos one (Signed.stages_bound pos) hf g' l.le first l.le ap
    (zero_lt_one.trans_le rt.hL)
  have rate : 7*workError τ δ 1 η ≤ η :=
    (mul_le_mul_of_nonneg_right (by norm_num : (7:ℝ) ≤ 20) pos.le).trans rt.final
  refine ⟨z,Family.relax T (Matching.Joined.union T out pos.le)
    (mul_nonneg (by norm_num) pos.le) rate ?_,out.covered.trans
    (Matching.joint_loss ap rt.hL rt.many rt.small (second.trans (by unfold workError Signed.cutError; linarith only [pos])))⟩
  exact fun i => Finset.union_subset_union (a.mono i le_rfl (rad_low hi len)) (Finset.Subset.refl _)

#print axioms Layers.combine
end ConcreteF.JointWindow
