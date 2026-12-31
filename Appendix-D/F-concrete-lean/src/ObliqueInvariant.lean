import ObliqueRay

/-!
# The invariant vector from the ray of constants

It is at level one half on the whole named negative event. The
coordinate change in the conclusion includes multiplication by X.
-/
open scoped Classical
open RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.TwoCenter
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.JointWindow (UnitVector)
open ConcreteF.Child.Witness (rename swap10)
open ConcreteF.SecondChart (timesX)
open ExplicitCurve (E)
open RatFunc (C)
noncomputable section
namespace ConcreteF.Oblique
set_option maxHeartbeats 1150000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def act (m : Posn Ground) (c : Ground) (r : Groundˣ) :=
  (m*timesX)*Child.base c r*(m*timesX)⁻¹

theorem zero_act (m : Posn Ground) (r : Groundˣ) :
    act m 0 r = m*axis r*m⁻¹ := by
  rw [axis_conj, act, mul_inv_rev]
  group

variable {T : Table Ground} {m : Posn Ground} {u d N : ℕ}

theorem invariant (hu : 100 ≤ u) (hm : small omegaK u m)
    (price : E u ≤ N) (test : T.tests omegaK d) (size : (T.expand omegaK d).card ≤ 2*T.core.card)
    (hd : E u ≤ d) (p : Paint) :
    ∃ f : T.Point → ℝ, UnitVector T f ∧
    (∀ r : Groundˣ, C r.val ∈ opSet omegaK u →
      rootNorm T (shift T (act m 0 r) f - f) ≤ (u:ℝ)⁻¹) ∧
    ∀ i, ObliqueFreq.named T m N p i → atCore T f i = 1/2 := by
  obtain ⟨F,live,hF,err⟩ := RayLaw.scales omegaK hu
  let V := F.image axis
  have ne : V.Nonempty := live.image _
  let v := ObliqueFreq.half T d (RayLaw.height u) 0 (rename p swap10)
  have l := RayLaw.le_height u
  have h := Child.Witness.room hu
  have vunit : UnitVector T v := ObliqueFreq.half_unit (.inl rfl) (by omega) test size _
  have av : UnitVector T (Star.average T V v) := by
    have range := Star.average_range T ne (f:=v) (fun i => ⟨vunit.nn i,vunit.upper i⟩)
    exact ⟨Star.average_finite T V vunit.finite,fun i => (range i).1,
      fun i => (range i).2,Star.average_norm T ne vunit.finite vunit.norm⟩
  refine ⟨_,ChildSide.unit_shift av m,?_,?_⟩
  · intro r hr
    rw [zero_act,←shift_mul,inv_mul_cancel_right,shift_mul,rootNorm_shift_sub]
    apply Star.average_drift T ne vunit.finite vunit.norm (by omega)
    unfold V
    rw [Finset.card_image_of_injective _ axis_inj]
    exact (Nat.mul_le_mul (by omega) (boundary F r)).trans (err r hr)
  intro i ev
  apply Star.average_value T ne
  intro g hg
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hg
  have z : C (0:Ground) ∈ opSet omegaK (RayLaw.height u) := by rw [map_zero]; exact opSet_zero _ _
  have sm : small omegaK (RayLaw.height u+3) (axis s) := rowOp_small z z (hF s hs)
  have move := sm.inv.mul hm.inv
  refine covers ev (hF s hs) (by omega) ?_
  exact Finset.mem_image₂.mpr ⟨_,mem_pool.mpr (move.mono (by omega)),_,i.1.property,mul_assoc _ _ _⟩

#print axioms invariant
end ConcreteF.Oblique
