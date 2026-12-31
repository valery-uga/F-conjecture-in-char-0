import ResidualTarget
import CRTLatticeRelative

/-!
# One exact coupling at all places of a finite target

For a specified place the target box has radius strictly below one.
It therefore lies in the active set from the start of each round.
All list dilations are the identity there. Conditioning the cell laws
on the original target then gives the desired simultaneous coupling,
with one field scale per place, independently of the target draw.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve MeasureTheory Metric
open RationalSections.Localization (placeMap AllPlaces placeNorm norm_placeMap)
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.TriEnergy.Residual.Cyclic
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4900
set_option maxHeartbeats 1800000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {S : Finset (AllPlaces Ground)}
    {X I J : Type} [Fintype I] [Fintype X] {o : Offer Groundˣ J} {B C n e : ℕ}
    {t : ℝ} {p : Program P I X o {(1,0)} t C} {f : ↥S → X → Groundˣ} {w : X → ℝ}

structure Aimed (p : Program P I X o {(1,0)} t C) (f : ↥S → X → Groundˣ)
    (w : X → ℝ) (B : ℕ) : Prop where
  size : AimBound f B
  paid : B ≤ C
  sub : ∀ v, Sum.inr v ∈ S → v ∈ P
  weights : ∀ r, (p.data r).w = w
  blocks : ∀ r b, (p.data r).base b = targetArc P f size.big b

namespace Aimed
variable (a : Aimed p f w B)
include a

theorem arch (r : Fin p.rounds) (b : X) {x : Lattice.Space P}
    (hx : x ∈ (p.data r).pool.carrierAt b) (v : InfinitePlace Ground)
    (hv : Sum.inl v ∈ S) :
    ‖x.1 v - v.embedding (f ⟨_,hv⟩ b).val‖ ≤ ((B:ℝ)^4)⁻¹ := by
  obtain ⟨i,n,h⟩ := hx
  have d := mem_closedBall.mp (h.1 v (Set.mem_univ _))
  rw [dist_eq_norm] at d
  change ‖x.1 v - ((p.data r).base b).c v‖ ≤ ((p.data r).base b).R v at d
  rw [a.blocks] at d
  simpa only [targetArc,extendAim,dif_pos hv] using d

theorem fin (r : Fin p.rounds) (b : X) {x : Lattice.Space P}
    (hx : x ∈ (p.data r).pool.carrierAt b) (v : Place)
    (hv : Sum.inr v ∈ S) :
    ‖x.2 ⟨v,a.sub v hv⟩ - placeMap (.inr v) (f ⟨_,hv⟩ b).val‖ ≤ ((B:ℝ)^4)⁻¹ := by
  let u : ↥P := ⟨v,a.sub v hv⟩
  obtain ⟨i,n,h⟩ := hx
  have off : u ∉ (p.data r).pool.sites i := by
    intro active
    have ring := (p.data r).outside b u ((p.data r).fresh i u active)
    rw [a.blocks] at ring
    exact target_active f a.size.big b u hv ring
  have d := mem_closedBall.mp (h.2 u (Set.mem_univ _))
  rw [dist_eq_norm] at d
  have eq := ((p.data r).pool.base b).inflated_off ((p.data r).pool.nz i) n off
  unfold Reservation.Pool.frame at d
  rw [eq.1,eq.2] at d
  change ‖x.2 u - ((p.data r).base b).d u‖ ≤ ((p.data r).base b).S u at d
  rw [a.blocks] at d
  simpa only [targetArc,extendAim,u,dif_pos hv,if_pos hv] using d

theorem relative (hn : 0 < n) (size : n ≤ B) (r : Fin p.rounds) (g : p.Exps) :
    ∃ u : ↥S → Groundˣ, ∀ b x, x ∈ (p.data r).pool.carrierAt b →
      ∀ v : ↥S, placeNorm v.val ((u v).val * p.draw g x / (f v b).val - 1) ≤ (n:ℝ)⁻¹ := by
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have n1 : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have step := a.paid.trans ((scale_grows C).trans (E.grows _))
  obtain ⟨u,hu⟩ := relative_scales S a.sub p.ctl.hn (point p.G g) (inv_pos.mpr n0) n1
  refine ⟨u,?_⟩
  intro b x hx
  apply hu (p.draw g x) (fun v => (f v b).val)
  · intro v hv
    refine relative_error a.size.big step hn size
      ((map_ne_zero v.embedding).mpr (f ⟨_,hv⟩ b).ne_zero) ?_
      (p.arch g x v) (a.arch r b hx v hv)
    rw [← map_inv₀,InfinitePlace.norm_embedding_eq]
    exact a.size.inverse ⟨_,hv⟩ b
  intro v hv
  refine relative_error a.size.big step hn size
    ((map_ne_zero (placeMap (.inr v))).mpr (f ⟨_,hv⟩ b).ne_zero) ?_
    (p.fin g x ⟨v,a.sub v hv⟩) (a.fin r b hx v hv)
  rw [← map_inv₀,norm_placeMap]
  exact a.size.inverse ⟨_,hv⟩ b

variable [Nonempty I]

theorem coupled (hn : 0 < n) (size : n ≤ B) (r : Fin p.rounds) (g : p.Exps)
    (q : ScalarLaw omegaK e t) (h : Atomic (p.data r).pool.sample (p.draw g) (scalar q)) :
    ∃ u : ↥S → Groundˣ, Nonempty (Coupling q.p w (fun l b =>
      ∀ v : ↥S, placeNorm v.val ((u v).val*l.val/(f v b).val-1) ≤ (n:ℝ)⁻¹) t) := by
  obtain ⟨u,good⟩ := a.relative hn size r g
  rw [← a.weights r]
  exact ⟨u,p.coupling r g q h (fun l b => ∀ v : ↥S,
    placeNorm v.val ((u v).val*l/(f v b).val-1) ≤ (n:ℝ)⁻¹) good⟩

theorem pair (hn : 0 < n) (size : n ≤ B) (depth : supportDepth C ≤ e)
    (T : Table Ground) : PairExperiment T o (fun q : ScalarLaw omegaK e t =>
      ∃ u : ↥S → Groundˣ, Nonempty (Coupling q.p w (fun l b =>
        ∀ v : ↥S, placeNorm v.val ((u v).val*l.val/(f v b).val-1) ≤ (n:ℝ)⁻¹) t)) :=
  p.horizontal depth (a.coupled hn size) T

#print axioms relative
#print axioms coupled
#print axioms pair
end Aimed
end ConcreteF.TriEnergy.Residual.FixedField
