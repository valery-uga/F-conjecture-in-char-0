import ResidualProductPi
import ResidualSample

/-!
# Refinement of a box by finitely many multiplicative translates

These estimates also apply to other measurable actions. The choice
of the finite multiplier law comes from the masses of the cells of
a measurable partition. It is independent of the test function.
-/
open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ρ : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

namespace TV

/-- Discarding an exceptional set costs twice its mass. -/
theorem exceptional {G : Set X} (hG : MeasurableSet G) {a c : ℝ}
    (loss : μ.real Gᶜ ≤ a) (hc : 0 ≤ c)
    {f g : X → ℝ} (fint : Integrable f μ) (gint : Integrable g μ)
    (fb : ∀ x, |f x| ≤ 1) (gb : ∀ x, |g x| ≤ 1)
    (h : ∀ᵐ x ∂μ, x ∈ G → |f x - g x| ≤ c) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ c + 2*a := by
  rw [← integral_sub fint gint]
  apply abs_integral_le_integral_abs.trans
  have i : Integrable (Gᶜ.indicator fun _ => (2:ℝ)) μ :=
    (integrable_const _).indicator hG.compl
  have le : (fun x => |f x - g x|) ≤ᵐ[μ] fun x => c + Gᶜ.indicator (fun _ => (2:ℝ)) x := by
    filter_upwards [h] with x hx
    by_cases good : x ∈ G
    · rw [indicator_of_notMem (show x ∉ Gᶜ from fun g => g good), add_zero]
      exact hx good
    rw [indicator_of_mem (show x ∈ Gᶜ from good)]
    have ab := abs_sub _ _ |>.trans (add_le_add (fb x) (gb x))
    linarith
  apply (integral_mono_ae (fint.sub gint).abs ((integrable_const _).add i) le).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const c) i, integral_const, probReal_univ,one_smul,
      integral_indicator_const _ hG.compl,smul_eq_mul]
  linarith

/-- Conditioning on the second draw preserves the initial variation estimate. -/
theorem condition {F : X × Y → X} (m : Measurable F) {b : ℝ}
    (close : ∀ᵐ y ∂ρ, TV b μ (μ.map fun x => F (x,y))) :
    TV b μ ((μ.prod ρ).map F) := by
  intro f hf fb
  have mf : Measurable (f ∘ F) := hf.comp m
  have fi : Integrable (fun p => f (F p)) (μ.prod ρ) := integrable mf (fun _ => fb _)
  let d (y : Y) := (∫ x, f x ∂μ) - ∫ x, f (F (x,y)) ∂μ
  have h : ∀ᵐ y ∂ρ, |d y| ≤ b := by
    filter_upwards [close] with y hy
    have l := hy f hf fb
    have ms : Measurable (fun x => F (x,y)) := m.comp (measurable_id.prodMk measurable_const)
    rw [integral_map ms.aemeasurable hf.aestronglyMeasurable] at l
    exact l
  have hd := bound h
  unfold d at hd
  rw [integral_sub (integrable_const (∫ x, f x ∂μ)) fi.integral_prod_right,
      integral_const, probReal_univ, one_smul] at hd
  rw [integral_map m.aemeasurable hf.aestronglyMeasurable,
    integral_prod_symm _ fi]
  exact hd

end TV

variable {I : Type} [Fintype I]

private theorem partition_integrable {s : X → I} (hs : Fibers s) (f : I → ℝ) :
    Integrable (fun x => f (s x)) μ := by
  let g (i : I) := {x | s x = i}.indicator (fun _ => f i)
  have eq : (fun x => f (s x)) = fun x => ∑ i, g i x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (s x) (Finset.mem_univ _)]
    · simp [g]
    intro i _ ne
    exact indicator_of_notMem (show x ∉ {t | s t = i} from fun e => ne (Eq.symm e)) _
  rw [eq]
  apply integrable_finsetSum
  exact fun i _ => (integrable_const _).indicator (hs i)

/-- The finite law may be chosen using only the partition and the original
probability measure. The argument is valid for products of any size. -/
theorem refinement {F : X × Y → X} (m : Measurable F)
    {s : X → I} (hs : Fibers s) (r : I → X)
    {G : Set X} (hG : MeasurableSet G) {a b c : ℝ}
    (loss : μ.real Gᶜ ≤ a) (hc : 0 ≤ c)
    (first : ∀ᵐ y ∂ρ, TV b μ (μ.map fun x => F (x,y)))
    (second : ∀ᵐ x ∂μ, x ∈ G → TV c (ρ.map fun y => F (x,y))
      (ρ.map fun y => F (r (s x),y))) :
    ∃ q : Law I, Atomic μ s q ∧
      ∀ f : X → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
        |(∫ x, f x ∂μ) - q.eval (fun i => ∫ y, f (F (r i,y)) ∂ρ)| ≤ b+c+2*a := by
  let q : Law I := fromFibers (μ := μ) (S := Finset.univ) hs
    (Eventually.of_forall fun _ => Finset.mem_univ _)
  have qa : Atomic μ s q := fromFibers_atomic _ _
  refine ⟨q,qa,?_⟩
  intro f hf fb
  have mf : Measurable (f ∘ F) := hf.comp m
  have fi : Integrable (fun p => f (F p)) (μ.prod ρ) := TV.integrable mf (fun _ => fb _)
  let g (x : X) := ∫ y, f (F (x,y)) ∂ρ
  have gb (x : X) : |g x| ≤ 1 := TV.bound (Eventually.of_forall fun _ => fb _)
  have test : ∀ᵐ x ∂μ, x ∈ G → |g x - g (r (s x))| ≤ c := by
    filter_upwards [second] with x hx
    intro good
    have e := hx good f hf fb
    have ms (u : X) : Measurable (fun y => F (u,y)) :=
      m.comp (measurable_const.prodMk measurable_id)
    rw [integral_map (ms x).aemeasurable hf.aestronglyMeasurable,
        integral_map (ms _).aemeasurable hf.aestronglyMeasurable] at e
    exact e
  have h := TV.exceptional hG loss hc (f := g) (g := fun x => g (r (s x)))
      fi.integral_prod_left (partition_integrable hs (fun i => g (r i))) gb
      (fun _ => gb _) test
  have init := TV.condition m first f hf fb
  rw [integral_map m.aemeasurable hf.aestronglyMeasurable,
      integral_prod _ fi] at init
  rw [qa, add_assoc]
  exact (abs_sub_le _ _ _).trans (add_le_add init h)

#print axioms TV.condition
#print axioms TV.exceptional
#print axioms refinement
end ConcreteF.TriEnergy.Residual
