import Scales

/-!
# The observations on a given mass table

All tests in this file refer to actual colors of rational sections.
The arithmetic of the finite rings and the measure estimates for both
terms of the final count are derived from these observations.
-/
open NumberField RationalSections RationalSections.LabelHeight RationalSections.Compactness
open scoped NumberField Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF
set_option maxRecDepth 3400
set_option maxHeartbeats 1600000

theorem cut_nn {I : Type*} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (A : I → Prop)
    (i : I) : 0 ≤ cut w A i := mul_nonneg (hw i) (flag_nn _)

theorem cut_le {I : Type*} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (A : I → Prop)
    (i : I) : cut w A i ≤ w i := mul_le_of_le_one_right (hw i) (flag_le _)

theorem of_cut_pos {I : Type*} {w : I → ℝ} {A : I → Prop} {i : I}
    (h : 0 < cut w A i) : A i := by
  by_contra n
  rw [Final.cut,flag_false n,mul_zero] at h
  exact lt_irrefl _ h

theorem cut_sum {I V : Type*} [Fintype V] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : V → I → Prop} (disj : ∀ i v u, A v i → A u i → v = u) (i : I) :
    (∑ v, cut w (A v) i) ≤ w i := by
  by_cases h : ∃ v, A v i
  · obtain ⟨v,hv⟩ := h
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · exact cut_le hw _ _
    intro u _ ne
    rw [Final.cut,flag_false (fun g => ne (disj i _ _ g hv)),mul_zero]
  rw [Finset.sum_eq_zero (fun v _ => by
    rw [Final.cut,flag_false (fun g => h ⟨v,g⟩),mul_zero])]
  exact hw i

private theorem three_named : ∀ a b c : Fin 4,
    ({a,b,c} : Finset (Fin 4)) = {1,2,3} →
    c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ a ∧ c ≠ b ∧ a ≠ b := by decide +kernel

theorem anchor_named {k : Type*} [Field k] {T : Table k} {i : T.Active}
    (h : seen {0,1,RatFunc.X} (T.colors i)) : ∃ p, T.poleNaming p i := by
  obtain ⟨c,a,b,ca,cb,ab⟩ := three_named _ _ _ (SecondChart.seen_three.mp h)
  obtain ⟨n,e1,e2,e3⟩ := six _ _ _ c a b ca cb ab
  exact ⟨colorMap n,by simp only [Table.poleNaming,Table.constantAt,map_zero,map_one,e1,e2,e3,
    and_self]⟩

namespace Scales

variable (Q : Scales) (T : Table Ground)

def assigned (A : Q.V → T.Active → Prop) (v : Q.V) := cut T.wt (A v)

def orderPass (ξ : Q.V → Ground) : Q.V → TripleIndex → T.Active → Q.Draw → Prop :=
  polePass (T.jointCandidate Q.G Q.L Q.G' Q.L' zetaO ξ)

def odd : Q.Draw → T.Active → Prop :=
  drawOdd Q.G Q.L zetaO T.colors

/-- The two families of tags are each disjoint. No disjointness is
required between the original and the normalized lists. -/
structure Observations (A E : Q.V → T.Active → Prop) (e : Q.V → ℝ)
    (ξ : Q.V → Ground) : Prop where
  disjointA : ∀ i v u, A v i → A u i → v = u
  disjointE : ∀ i v u, E v i → E u i → v = u
  anchor : ∀ v i, E v i → seen {0,1,RatFunc.X} (T.colors i)
  move : ∀ v, CRT.CongruenceLaw (Q.place v) (Q.m v) omegaK (Q.d+5)
      (Q.assigned T A v) T.colors (e v)
  error : ∑ v, e v ≤ 1 / 2^900
  shifts : ∀ p, T.ShiftControl (jointPeriods Q.G Q.L Q.G' Q.L' zetaO) ξ
      (T.namedPositive (Q.assigned T E) p) (2^24)

namespace Observations
variable {Q T} {A E : Q.V → T.Active → Prop} {e : Q.V → ℝ} {ξ : Q.V → Ground}
variable (h : Q.Observations T A E e ξ)
include h

theorem fraction (v : Q.V) :
    (Q.L v).FractionMovement omegaK (Q.d+5) (Q.assigned T A v) T.colors (e v) :=
  CRT.fractionMovement _ rfl rfl (Q.local_small v) (h.move v)

theorem joint (core : Core T) :
    Joint Q.G Q.L omegaK Q.d (opSet omegaK actionDepth) T.wt T.colors
      (Q.assigned T A) e :=
  ⟨Q.same, Q.red, Q.global_small, Q.local_small, core.law, Q.room7, T.wt_nn,
    (fun _ => cut_nn T.wt_nn _), cut_sum T.wt_nn h.disjointA,
    fun v => (h.fraction v).integral⟩

theorem pole (core : Core T) :
    PoleControl Q.Z (Q.assigned T E) (Q.orderPass T ξ) (globalPoleTest Q.G Q.L zetaO Q.π)
      (fun v i => Table.overCap (poleRes Q.G Q.L zetaO Q.π v)
        (T.jointCandidate Q.G Q.L Q.G' Q.L' zetaO ξ v i) (2^24)) := by
  have room : actionDepth - 3 + 3 ≤ actionDepth :=
    (Nat.sub_add_cancel ((show 3 ≤ 2^32 by decide).trans depth_lower)).le
  refine T.candidate_pole_control Q.same Q.red Q.link Q.root_quad Q.rate
    core.tests core.expand Q.global_small' room (Q.assigned T E)
    (fun _ => cut_nn T.wt_nn _) (fun _ => cut_le T.wt_nn _) ?_ ?_
    Q.rate' ξ h.shifts
  · exact fun v i p => anchor_named (h.anchor v i (of_cut_pos p))
  · exact fun i v u hv hu => h.disjointE i v u (of_cut_pos hv) (of_cut_pos hu)

/-- There is a tuple of simultaneous finite matrices for which the
event of weight four cannot be covered by the two contributions. -/
theorem uncovered (core : Core T) :
    ∃ a : Q.Draw, mass T.wt (Q.odd T a) = 4 ∧
      oddScore Q.G Q.L zetaO (Q.assigned T A) T.colors a +
        poleScore (Q.assigned T E) (Q.orderPass T ξ) a < 43/100 := by
  have p := h.pole core
  refine (h.joint core).common_miss Q.root_cube Q.root_ne Q.root_mem
    h.fraction h.error Q.rate Q.π _ _ _ p.nn p.total p.exc ?_
  intro v i hi nx
  obtain ⟨f,hf,hit⟩ := p.cap v i hi nx
  refine ⟨f,hf,fun t a good => ?_⟩
  obtain ⟨b,mem,eq⟩ := hit t a good
  exact (show (Q.L v).firstResidue (Q.π v)
    (globalPole Q.G zetaO t (fun u => (a u).val)) = b from eq).symm ▸ mem

theorem no_cover (core : Core T) {J : Type*} [Fintype J]
    (s : Stages T.wt E J) (piece : Q.Draw → TripleIndex → T.Active → Prop)
    (assigned : ∀ a, Candidates T.wt (Q.odd T a) (piece a))
    (travel : ∀ a t, Transports s A (fun v i => Q.orderPass T ξ v t i a) (piece a t)) :
    False :=
  no_transport (h.joint core) Q.root_cube Q.root_ne Q.root_mem h.fraction
    h.error Q.rate Q.π _ (h.pole core) s piece assigned travel

end Observations
end Scales

#print axioms Scales.Observations.joint
#print axioms Scales.Observations.pole
#print axioms Scales.Observations.uncovered
#print axioms Scales.Observations.no_cover
end ConcreteF
