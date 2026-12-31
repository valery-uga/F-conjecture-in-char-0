import LinearAxisSamples
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.SecondChart (sec seen_three)
open ConcreteF.ObliqueFreq (named)
open ConcreteF.TriEnergy.Signed (atCore)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} {b : Second a y}
    {m : Posn Ground} {i : T.Active}
namespace RayAnchor
variable (w : b.RayAnchor)

def failure (m : Posn Ground) (i : T.Active) :=
  LinearChild.last T m x b.rayStart b.rayLast i ∧ b.starLoss ≤ atCore T w.f i

theorem axis (e : w.failure m i) : b.onRayAxis m i := by
  have tr := e.1.1.2
  have order : seen ({1,X,0}:Finset (RatFunc Ground)) (T.colors i ∘ m) := by
    rw [show ({1,X,0}:Finset (RatFunc Ground)) = {0,1,X} by ext; simp; tauto]
    exact tr
  exact ⟨order,e.1.2.1.2,fun ex => e.1.2.2 (ex.symm RatFunc.X_ne_zero)⟩

def listed (m : Posn Ground) (s : Two.Index b.rayFlat) (i : T.Active) :=
  w.labelled m s.1 s.2.2.2.val.1 s.2.2.1.val.1 i

theorem assign (e : w.failure m i) : ∃ s, w.listed m s i := by
  have ev := w.axis e
  obtain ⟨s,_,c1,cX,c0,neX,ne0,hX,h0⟩ := FrameSide.pick ev
  have z : w.active i := ⟨e.1.1.1,e.2⟩
  have inX := plane_mono (show b.rayFlat ≤ b.rayLast from b.ray_cap.trans (jump_order (by decide) _)) (Finset.mem_image_of_mem sec s.2.2.1.property)
  have in0 := plane_mono (show b.rayFlat ≤ b.rayLast from b.ray_cap.trans (jump_order (by decide) _)) (Finset.mem_image_of_mem sec s.2.2.2.property)
  have sx := on_axis (FrameSide.confined ev inX (.inl hX))
  have sz := on_axis (FrameSide.confined ev in0 (.inr h0))
  refine ⟨s,z,⟨c0,cX,c1,e.1.2.2⟩,c0,cX,?_,?_,?_,?_⟩
  · intro eq
    apply ne0
    rw [sz,eq,map_zero,zero_mul]
  · intro eq
    apply neX
    rw [sx,eq,map_one,one_mul]
  · rw [← sz]
    exact (congrArg s.1.val h0).trans c0
  rw [← sx]
  exact (congrArg s.1.val hX).trans cX

theorem cost_per_index (core : Core T) (ax : LinearChild.Axis m b.rayStart) (v : b.AxisWindow m)
    (s : Two.Index b.rayFlat) :
    mass T.wt (fun i => w.listed m s i ∧ AxisPrice.sideLevel b ≤ atCore T v.f i) ≤ 3*AxisPrice.stepOne b := by
  obtain ⟨⟨R⟩,⟨S⟩⟩ := v.both
  have lev : b.rayFlat ≤ w.laterInput := b.ray_cap.trans
    ((jump_order (by decide : 11002 ≤ 16000) _).trans w.above_fee)
  have sh (z : ↥(points b.rayFlat)) :=
    opSet_mono _ lev ((mem_points _).mp z.property).1
  exact (w.count_returns ax core s.1 (v.ratio_short w)
    (sh s.2.2.2) (sh s.2.2.1) (WordEst.inv_pos_of (Regular.p100 (AxisPrice.secnd_big b))) R S).trans (AxisPrice.total_pay b)

theorem last_bound (core : Core T) (ax : LinearChild.Axis m b.rayStart) :
    mass T.wt (w.failure m) ≤ 2*b.rayError := by
  obtain ⟨v⟩ := b.axis_offer m ax core
  let F := fun s i => w.listed m s i ∧ AxisPrice.sideLevel b ≤ atCore T v.f i
  have h : mass T.wt (fun i => ∃ s, F s i) ≤ b.rayError := by
    refine (mass_exists_le _ T.wt_nn F).trans
      ((Finset.sum_le_sum (fun s _ => w.cost_per_index core ax v s)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact AxisPrice.names_pay b
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn v.miss h).trans_eq (by ring))
  intro i e
  rcases lt_or_ge (atCore T v.f i) (AxisPrice.sideLevel b) with lo|hi
  · exact .inl ⟨w.axis e,lo⟩
  obtain ⟨s,hs⟩ := w.assign e
  exact .inr ⟨s,hs,hi⟩


end RayAnchor

theorem axis_estimate (b : Second a y) (core : Core T) : b.AxisEstimate := by
  intro m ax
  obtain ⟨w⟩ := b.anchor_exists core
  have z := mass_or T.wt_nn w.cover (w.last_bound core ax)
  have cost : 3*b.rayError ≤ LinearChild.loss b.rayStart := by
    have hi := b.ray_high
    have pay : ExplicitCurve.P b.rayStart ≤ b.rayUnit :=
      (P_le_jump 0 _).trans (jump_comp (by decide) (by decide))
    have u := ratio_charge hi le_rfl pay (show 1 ≤ b.rayStart from primeP_prime.pos.trans_le hi)
      (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
    simpa only [Nat.cast_one,one_mul,rayError,LinearChild.loss] using u
  refine (mass_mono T.wt_nn ?_).trans (z.trans (by linarith only [cost]))
  intro i e
  rcases lt_or_ge (atCore T w.f i) b.starLoss with lo|hi
  · exact .inl ⟨e.1.1,lo⟩
  exact .inr ⟨e,hi⟩

theorem actual_rays (b : Second a y) (core : Core T) :
    ∀ ξ, b.full ξ → ∀ p t, b.scales.RayInputs T (late b.clock) ξ p t a.tag :=
  b.trials_from_axis core (b.axis_estimate core)

#print axioms actual_rays
end ConcreteF.Windows.Second
