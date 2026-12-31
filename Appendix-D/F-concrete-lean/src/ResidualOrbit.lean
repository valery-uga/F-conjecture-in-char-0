import ResidualShift

/-!
# Stability of the law attached to one list of scalars

The same shift is used in all coordinates. Its part on the reserved
places preserves every component of the list law exactly. The remaining
part commutes with the generators. Only a single outer face of the
ordinary exponent box is lost, independently of the number of generators.
-/
open MeasureTheory Set
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

open Cyclic
variable {X J : Type} [MeasurableSpace X] [Fintype J] [DecidableEq J]
    {N : ℕ} {μ : Measure X} {t : ℝ}

theorem TV.cyclic {ν : Grid J N → Measure X} [∀ g, IsProbabilityMeasure (ν g)]
    (i : J) {s : X → X} (m : Measurable s)
    (push : ∀ g, ¬edge i g → (ν g).map s = ν (bump N i * g)) :
    TV (2/((N:ℝ)+2)) (Residual.mixture (Law.uniform _) ν)
      ((Residual.mixture (Law.uniform _) ν).map s) := by
  have pr : ∀ g, IsProbabilityMeasure ((ν g).map s) :=
    fun g => Measure.isProbabilityMeasure_map m.aemeasurable
  intro f hf fb
  rw [map_mixture _ _ m,integral_mixture _ _ hf fb,integral_mixture _ _ hf fb,
    Law.uniform_eval,Law.uniform_eval]
  have eq : (𝔼 g, ∫ x, f x ∂ν (bump N i * g)) = 𝔼 g, ∫ x, f x ∂ν g :=
    Fintype.expect_equiv (Equiv.mulLeft _) _ _ (fun _ => rfl)
  let Y := fun g => (∫ x, f x ∂ν (bump N i * g)) - ∫ x, f x ∂(ν g).map s
  have le (g : Grid J N) : |Y g| ≤ 2*flag (edge i g) := by
    by_cases e : edge i g
    · rw [flag_true e,mul_one]
      refine (abs_sub _ _).trans ?_
      exact (add_le_add (TV.bound (Filter.Eventually.of_forall fb))
        (TV.bound (Filter.Eventually.of_forall fb))).trans_eq (by norm_num)
    simp only [Y,push g e,sub_self,abs_zero,flag_false e,mul_zero,le_refl]
  rw [← eq,← Finset.expect_sub_distrib]
  have a := (Law.uniform (Grid J N)).abs_le Y
  rw [Law.uniform_eval,Law.uniform_eval] at a
  refine a.trans ((expect_mono le).trans_eq ?_)
  rw [← Finset.mul_expect,edge_probability]
  ring

section Shift
variable [AddCommGroup X] [MeasurableSub X]

theorem TV.fixed_shift {s : X → X} (sm : Measurable s)
    (sub : ∀ x y, s (x-y) = s x-s y) (p a : X)
    (fixed : s (p-a) = p-a) (inv : shiftBy μ a = μ)
    (close : TV t μ (μ.map s)) :
    TV t (shiftBy μ p) ((shiftBy μ p).map s) := by
  have eq : shiftBy μ p = shiftBy μ (p-a) := by
    calc
      shiftBy μ p = shiftBy (shiftBy μ a) (p-a) := by
        rw [shiftBy_shiftBy,add_sub_cancel]
      _ = _ := by rw [inv]
  rw [eq]
  have m : Measurable (fun x => x-(p-a)) := by fun_prop
  have h := close.map m
  unfold shiftBy
  rw [Measure.map_map sm m]
  rw [Measure.map_map m sm] at h
  rw [sub] at fixed
  simp only [Function.comp_def,sub,fixed] at h ⊢
  exact h
end Shift

section Orbit
variable [CommRing X] [MeasurableMul₂ X]

def factor (M : J → X) (d : X) (g : Grid J N) := d * point M g

def slice (M : J → X) (d : X) (μ : Measure X) (g : Grid J N) :=
  μ.map (fun x => factor M d g * x)

instance slice_prob [IsProbabilityMeasure μ] (M : J → X) (d : X) (g : Grid J N) :
    IsProbabilityMeasure (slice M d μ g) :=
  Measure.isProbabilityMeasure_map (measurable_const.mul measurable_id).aemeasurable

def orbitLaw (M : J → X) (d : X) (N : ℕ) (μ : Measure X) :=
  mixture (Law.uniform (Grid J N)) (slice M d μ)

instance orbitLaw_prob [IsProbabilityMeasure μ] (M : J → X) (d : X) (N : ℕ) :
    IsProbabilityMeasure (orbitLaw M d N μ) := by
  unfold orbitLaw
  infer_instance

theorem orbitLaw_stable [IsProbabilityMeasure μ] (M : J → X) (d : X) (i : J)
    (wide : 1 ≤ ((N:ℝ)+2)*t) :
    TV (2*t) (orbitLaw M d N μ) ((orbitLaw M d N μ).map fun x => M i*x) := by
  refine (TV.cyclic (ν := slice M d μ (N := N)) i
    (show Measurable (fun x => M i*x) by fun_prop) ?_).mono ?_
  · intro g he
    unfold slice factor
    rw [Measure.map_map (by fun_prop) (by fun_prop),bump_point M i g he]
    congr 1
    funext x
    simp only [Function.comp_apply]
    ac_rfl
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [wide])

theorem orbitLaw_shift [MeasurableSub X] [IsProbabilityMeasure μ] (M : J → X)
    (d : X) (i : J) (wide : 1 ≤ ((N:ℝ)+2)*t) (p a : X)
    (fixed : M i*(p-a) = p-a)
    (inv : ∀ g : Grid J N, shiftBy (slice M d μ g) a = slice M d μ g) :
    TV (2*t) (shiftBy (orbitLaw M d N μ) p)
       ((shiftBy (orbitLaw M d N μ) p).map fun x => M i*x) := by
  refine TV.fixed_shift (show Measurable (fun x => M i*x) by fun_prop) (mul_sub (M i))
    p a fixed ?_ (orbitLaw_stable M d i wide)
  unfold orbitLaw
  rw [shiftBy_mixture]
  simp only [inv]

end Orbit

#print axioms TV.cyclic
#print axioms orbitLaw_shift
end ConcreteF.TriEnergy.Residual
