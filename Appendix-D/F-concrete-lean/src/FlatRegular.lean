import FlatQuadratic

/-!
# Translations on a regular child after a bounded chart change

Translate by constants in the normalized coordinates. The resulting
direction before normalization is the difference of the two original
endpoints. The final samples are actual distinct elements of Ground.
-/
open scoped Classical
open ExplicitCurve (H E P)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.Physical
open ConcreteF.TriEnergy.Signed (moveConst atCore addWin)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.JointWindow (Across UnitVector)
open ConcreteF.Child (loss rate reps)
open ConcreteF.Pencil (frame frameRow frame_drift frame_norm frame_mass frame_size frame_tests)
noncomputable section
namespace ConcreteF.Windows.FrameSide
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {u : ℕ} {m : Posn Ground}

def tau (u : ℕ) := (E u:ℝ)⁻¹

theorem rates (big : primeP ≤ u) :
    ConcreteF.Pencil.Paid u (E (E u)) loss (rate loss (tau u)) ∧
    reps loss (tau u) ≤ E (E u) := by
  have hi := big.trans (E.grows _)
  have h := Regular.p100 hi
  have dp := Regular.Rate.small hi (Child.loss_low hi)
  have tp := Regular.Rate.small hi (le_refl ((E u:ℝ)⁻¹))
  have co := Child.reps_cost hi dp tp
  have t1 : tau u ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le hi)
  have l : rate loss (tau u) ≤ 1 := div_le_one_of_le₀
    ((mul_le_one₀ Child.ltop tp.pos.le t1).trans (by norm_num)) (by norm_num)
  have pay : Regular.Rate (E u) 1 (rate loss (tau u)) := by
    have a : (E u:ℝ)⁻¹ ≤ loss/4 := by
      have v : (2:ℝ)^52 ≤ E u := by
        exact_mod_cast ((by decide +kernel : 2^52 ≤ 2^816).trans (primeP_large.le.trans hi))
      exact (inv_anti₀ (by norm_num) v).trans (by norm_num [loss])
    have d := (Regular.Rate.small hi a).multiply tp
    rw [rate,show loss*tau u/4 = loss/4*tau u by ring]
    exact d
  exact ⟨Regular.full_payment big (E.grows _) (Child.loss_low hi) Child.ltop pay l,
    co.pay (by omega)⟩

theorem cost (big : primeP ≤ u) :
    H 6 ExplicitCurve.identity (E (E u)) + 3*u + 16 ≤ jump 8 u := by
  have lo := Regular.p100 big
  have m := (H 6 ExplicitCurve.identity).mono (E.grows (E (E u)))
  have up := m.trans (Child.max_price u)
  have old := (jump 7).grows u
  exact (show _ ≤ 4*jump 7 u + 40 by omega).trans ((RayStage.fit (lo.trans old)).trans
    ((P_le_jump 7 _).trans (jump_twice _ _)))

theorem shift_chart (m : Posn Ground) (hm : small omegaK u m) (s : Ground) :
    m * moveConst s = Row.motion (m 1-m 0) s * m := by
  obtain ⟨a,b,r,t,_,_,_,_,formula⟩ := hm
  ext1 v
  simp only [Equiv.Perm.mul_apply,moveConst,Row.motion,translation_apply,formula,
    map_add,RationalSections.LabelHeight.sub_const,map_one,map_zero]
  ring

theorem push {g : (frame T m).Point → ℝ} (unit : UnitVector (frame T m) g) :
    UnitVector T (shift T m g) :=
  ⟨(show FiniteVec T g from unit.finite).shift m,shift_nonneg T m unit.nn,fun i => unit.upper (T.act m⁻¹ i),
    (frame_norm T m g).trans_le unit.norm⟩

structure Supply (T : Table Ground) (m : Posn Ground) (u : ℕ) where
  f : T.Point → ℝ
  unit : UnitVector T f
  miss : mass T.wt (fun i => Cert (plane u) (T.colors i ∘ m) ∧
    f (row T T.core i) < tau u) ≤ loss
  scalars : Fin (reps loss (tau u)) → Ground
  inj : Function.Injective scalars
  short : ∀ i, RatFunc.C (scalars i) ∈ opSet omegaK (jump 8 u)
  move : ∀ i, rootNorm T (shift T (Row.motion (m 1 - m 0) (scalars i)) f-f) ≤ rate loss (tau u)

theorem supply (core : Core T) (big : primeP ≤ u) (hm : small omegaK u m)
    (price : jump 8 u ≤ actionDepth) : Nonempty (Supply T m u) := by
  obtain ⟨paid,few⟩ := rates big
  have a := (cost big).trans price
  obtain ⟨c,ac,kc,g,unit,joint,miss⟩ :=
    ConcreteF.Pencil.prepared ExplicitCurve.identity paid (frame_tests hm a core.tests)
      (frame_size hm a core.expand) le_rfl
  have h := paid.range
  have hi := h.big.trans ac
  have dr := (TriEnergy.Pencil.axes joint).1
  have width := ConcreteF.Pencil.width_paid h.degree (h.input.trans ac)
    (paid.first.trans ac) (paid.next.trans ac)
  have narrow := (Second.width_step (hi.trans (E.grows _))).trans width
  have dep := Child.output_depth (E c) (hi.trans (E.grows _))
  have motion := dr.weaken (TriEnergy.Residual.FixedField.sites_mono (E.grows _)) narrow dep le_rfl
  obtain ⟨s,inj,mem⟩ := Child.samples_add (hi.trans (E.grows _)) (Child.samples_cap _)
    (Child.samples_width (hi.trans (E.grows _))) (few.trans (ac.trans
      ((E.grows _).trans (P.grows _))))
  have lim := (dep.trans kc).trans ((Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ 16).trans (cost big)))
  refine ⟨⟨shift T m g,push unit,?_,s,inj,fun i =>
    opSet_mono _ lim (Signed.mem_addWin.mp (mem i)).1,?_⟩⟩
  · rw [← frame_mass T m] at miss
    refine (mass_mono T.wt_nn ?_).trans miss
    intro i e
    have eq : (frame T m).colors (frameRow T m i) = T.colors i ∘ m :=
      funext (ConcreteF.Pencil.frame_colors T m i)
    exact ⟨eq.symm ▸ e.1,e.2.trans_le
      (Regular.threshold_rate big le_rfl (Child.loss_low big) Child.ltop)⟩
  intro i
  rw [frame_drift T m g (shift_chart m hm (s i))]
  exact motion _ (mem i)

#print axioms supply
end ConcreteF.Windows.FrameSide
