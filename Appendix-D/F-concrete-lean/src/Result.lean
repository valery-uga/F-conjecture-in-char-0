import ArchFinish
import CofactorOrder
import LocalHesseConcrete

/-!
# The prescribed polynomial box in characteristic zero

The arithmetic theorem checkProposed_true has no hypotheses. Its proof
uses the explicit finite bounds, without evaluating the enormous search.
The geometric theorem counterexample uses the standard moduli-space
data of ZeroMain.Space and ZeroMain.Space.StandardFacts. The theorem
complex_counterexample fixes the complex root appearing in the paper.
The intermediate implications below record how the proof is assembled.
-/

open scoped Classical
open CategoryTheory AlgebraicGeometry ZeroMain
open RationalSections.LabelHeight
noncomputable section
namespace ConcreteF

/-- The exact Boolean for the radius in equation (1.2). -/
theorem checkProposed_true : checkProposed = true :=
  Windows.Arch.Assembly.proposed

/-- The height equations admit no nonnegative decomposition on this box. -/
theorem fixed_not_decomposed : ¬decomposed fixedLabels :=
  checkProposed_iff.mp checkProposed_true

/-- Positivity of the integer used to normalize the separating divisor. -/
theorem fixed_minor_positive : 0 < minorTotal fixedLabels :=
  checkProposed_minor.mp checkProposed_true

universe u
variable {L : Type u} [Field L] [IsAlgClosed L] [CharZero L] {ξ : L}
    (hξ : IsPrimitiveRoot ξ (3*primeP)) (M : Space L Labels) (G : M.StandardFacts)

include hξ

/-- A Lean-checked computation of both degrees on the exact box, leaving
the single Boolean unevaluated. -/
theorem exact_geometry :
    Fintype.card (Option Labels) = marksN ∧
    Function.Injective (mark ξ dimD radius) ∧
    (∃! f : M.Curve, M.Realizes (mark ξ dimD radius) f) ∧
    ∀ f : M.Curve, M.Realizes (mark ξ dimD radius) f →
      (∃ π : M.X ⟶ P1 L, f.val ≫ π = 𝟙 _ ∧ IsClosedImmersion f.val) ∧
      (∀ c, 0 ≤ D M G (M.classes.F c)) ∧
      D M G (M.cycle f) = -(minorTotal fixedLabels : ℝ) ∧
      (∀ c, 0 ≤ D₁ M G (M.classes.F c)) ∧
      D₁ M G (M.cycle f) = (if checkProposed then -1 else 0) ∧
      (checkProposed = true → M.cycle f ∉ M.classes.FCone) := by
  obtain ⟨inj,unique,closed⟩ := fixed_family hξ M G
  refine ⟨fixed_count, inj, unique, fun f hf =>
    ⟨closed f hf, fixed_F_nef M G, fixed_degree hξ M G f hf, fixed_F_nef_normalized M G, ?_, ?_⟩⟩
  · cases e : checkProposed
    · have v := (checkProposed_zero hξ M G f hf).mp e
      rw [D₁,LinearMap.smul_apply,smul_eq_mul,v,mul_zero]
      rfl
    · exact ((checkProposed_geometry hξ M G e).2 f hf).2.2.2.2.1
  · exact fun yes => ((checkProposed_geometry hξ M G yes).2 f hf).2.2.2.2.2

/-- The goal as given in the exposition. In particular both divisors
and the marked family live on the same space. -/
def Verified {L : Type u} [Field L] (ξ : L)
    (M : Space L Labels) (G : M.StandardFacts) : Prop :=
  (∃! f : M.Curve, M.Realizes (mark ξ dimD radius) f) ∧
  ∀ f : M.Curve, M.Realizes (mark ξ dimD radius) f →
    IsClosedImmersion f.val ∧
    (∀ c, 0 ≤ D M G (M.classes.F c)) ∧ D M G (M.cycle f) < 0 ∧
    (∀ c, 0 ≤ D₁ M G (M.classes.F c)) ∧ D₁ M G (M.cycle f) = -1 ∧
    M.cycle f ∉ M.classes.FCone

theorem verification_iff : Verified ξ M G ↔ checkProposed = true := by
  refine ⟨?_,checkProposed_geometry hξ M G⟩
  rintro ⟨⟨f,hf,_⟩,done⟩
  exact (checkProposed_negative hξ M G f hf).mpr (done f hf).2.2.1

/-- The new argument supplies the sign, with no analytic premise. -/
theorem verified : Verified ξ M G :=
  checkProposed_geometry hξ M G checkProposed_true

/-- The marked curve, its retraction, and both intersection tests. -/
theorem counterexample :
    Fintype.card (Option Labels) = marksN ∧
    Function.Injective (mark ξ dimD radius) ∧
    (∃! f : M.Curve, M.Realizes (mark ξ dimD radius) f) ∧
    ∀ f : M.Curve, M.Realizes (mark ξ dimD radius) f →
      (∃ π : M.X ⟶ P1 L, f.val ≫ π = 𝟙 _ ∧ IsClosedImmersion f.val) ∧
      (∀ c, 0 ≤ D M G (M.classes.F c)) ∧
      D M G (M.cycle f) = -(minorTotal fixedLabels : ℝ) ∧
      D M G (M.cycle f) < 0 ∧
      (∀ c, 0 ≤ D₁ M G (M.classes.F c)) ∧ D₁ M G (M.cycle f) = -1 ∧
      M.cycle f ∉ M.classes.FCone := by
  obtain ⟨inj,unique,closed⟩ := fixed_family hξ M G
  refine ⟨fixed_count,inj,unique,?_⟩
  intro f hf
  have h := (verified hξ M G).2 f hf
  exact ⟨closed f hf,h.2.1,fixed_degree hξ M G f hf,h.2.2⟩

omit hξ in
/-- The root exp(2πi/(3p)) is the one in equation (1.1). -/
theorem complex_counterexample (model : Space ℂ Labels) (facts : model.StandardFacts) :
    Verified (Complex.exp (2 * Real.pi * Complex.I / ((3*primeP : ℕ) : ℂ))) model facts :=
  verified (Complex.isPrimitiveRoot_exp (3*primeP)
    (Nat.mul_pos (by decide) primeP_prime.pos).ne') model facts

#print axioms checkProposed_true
#print axioms fixed_not_decomposed
#print axioms fixed_minor_positive
#print axioms verified
#print axioms counterexample
#print axioms complex_counterexample
#check @checkProposed_true
#check @fixed_not_decomposed
#check @fixed_minor_positive
#check @verified
#check @counterexample
#check @complex_counterexample

/-! ## Intermediate reductions

These are also available independently of the final assembly. Their
additional hypotheses belong only to these intermediate implications.
-/

/-- Reduction to localization on finite tables. -/
theorem conditional_verification
    (localization : ∀ T : Table Ground, Core T → Windows.Localized T) :
    Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.positive_of_localization localization)

/-- This version gets the comparisons of two assignments of places
from positive functions with controlled displacements. It separates the
witnesses from the geometric alternatives and ray inputs. -/
theorem verification_from_witnesses
    (h : ∀ T : Table Ground, Core T → Windows.SupportedLocalization T) :
    Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.positive_of_witnesses h)

/-- The estimates on the two place readings and the pole tests follow
from fixed arithmetic windows of specified accuracy. This version lists
the remaining inputs explicitly in First, Second and Second.Data. -/
theorem verification_from_data
    (h : ∀ T : Table Ground, Core T → Windows.FiniteData T) : Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.positive_of_data h)

/-- This version also eliminates both third-representative estimates
and assigns the precise two-ray and second-plane tests to each branch. -/
theorem verification_from_estimates
    (h : ∀ T : Table Ground, Core T → Windows.LocalEstimates T) : Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.positive_of_estimates h)

/-- The finite two-ray inequality and both completions of a weak
side certificate are now consequences of Core. The conditions still
needed are displayed in LocalGeometry.lean. -/
theorem verification_from_remaining
    (h : ∀ T : Table Ground, Core T → Windows.RemainingEstimates T) : Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.positive_of_remaining h)

/-- See SupportedOnly.lean. Both certificate completions and the
second-plane estimate are now derived from the original table. -/
theorem verification_from_frontier
    (h : ∀ T : Table Ground, Core T → Windows.Outstanding T) : Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.positive_of_frontier h)

/-- With the explicit first place families, only the estimates and
choices in Initial.Unresolved remain assumptions of this route. -/
theorem verification_from_problem (h : Windows.LocalizationProblem) :
    Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.positive_of_problem h)

/-- The confined child estimate is also proved. The remaining geometric
condition concerns the fourth color, in addition to the analytic
estimates of Initial.Work and Second.Work. -/
theorem verification_from_work (h : Windows.WorkRemaining) :
    Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.positive_of_work h)

/-- Both geometric branches are discharged by Second.both_branches.
This implication isolates the analytic hypotheses. -/
theorem verification_from_analytic (h : Windows.AnalyticProblem) :
    Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.positive_of_analytic h)

/-- The actual horizontal trials now follow from the table rules. Its
assumptions concern the two place selections and their comparisons. -/
theorem verification_from_places (h : Windows.PlaceWorkProblem) :
    Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.positive_of_places h)

/-- A common first width and the refreshed horizontal tags are constructed.
The input here comprises the readings and color observations. -/
theorem verification_from_observations (h : Windows.ObservationProblem) :
    Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.positive_of_observations h)

/-- The two remaining estimates are stated for the strengthened table. -/
theorem verification_from_colors
    (motion : ∀ T : Table Ground, Windows.Envelope T → Windows.ColorEstimates T)
    (arch : ∀ T : Table Ground, Windows.Envelope T → Windows.ComplexEstimate T) :
    Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.positive_of_colors motion arch)

/-- Both finite-place tests follow from movement of nonzero colors. -/
theorem verification_from_active
    (motion : ∀ T : Table Ground, Windows.Envelope T → Windows.Colors.ActiveEstimate T)
    (arch : ∀ T : Table Ground, Windows.Envelope T → Windows.ComplexEstimate T) :
    Verified ξ M G :=
  verification_from_colors hξ M G (fun T env => Windows.Colors.estimates env (motion T env)) arch

/-- A triangle estimate covers every active point on a certified plane. -/
theorem verification_from_vertices
    (motion : ∀ T : Table Ground, Windows.Envelope T → Windows.Colors.VertexEstimate T)
    (arch : ∀ T : Table Ground, Windows.Envelope T → Windows.ComplexEstimate T) :
    Verified ξ M G :=
  verification_from_active hξ M G
    (fun T env => Windows.Colors.from_vertices env.charts.core (motion T env)) arch

/-- Both chart comparisons and the color observations now follow from
the common group witnesses and the exclusion of complex places. -/
theorem verification_from_coverage
    (place : ∀ T : Table Ground, Windows.Envelope T → Windows.Colors.PlaceEstimate T)
    (arch : ∀ T : Table Ground, Windows.Envelope T → Windows.ComplexEstimate T) :
    Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.Colors.positive place arch)

/-- The common group witness need only cover some place on each row.
The comparison with the earlier assigned place is included. -/
theorem verification_from_groups
    (group : ∀ T : Table Ground, Windows.Envelope T → Windows.Observe.GroupEstimate T)
    (arch : ∀ T : Table Ground, Windows.Envelope T → Windows.ComplexEstimate T) :
    Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.Observe.positive group arch)

/-- One width for all ordered faces with a later depth for the group tests. -/
theorem verification_from_shared
    (group : ∀ T : Table Ground, Windows.Envelope T → Windows.Observe.SharedEstimate T)
    (arch : ∀ T : Table Ground, Windows.Envelope T → Windows.ComplexEstimate T) :
    Verified ξ M G :=
  verification_from_coverage hξ M G (fun T env => Windows.Observe.from_shared env (group T env)) arch

/-- The simultaneous group witnesses and their finite-place observations
are proved on the original input. This reduction exposes the complex-place estimate separately. -/
theorem verification_from_complex
    (arch : ∀ T : Table Ground, Windows.Nested T → Windows.ComplexEstimate T) :
    Verified ξ M G :=
  (verification_iff hξ M G).mpr (Windows.Observe.positive_of_complex arch)

#print axioms verification_from_complex
#print axioms verification_from_shared
#print axioms verification_from_groups
#print axioms verification_from_coverage
#print axioms verification_from_vertices
#print axioms verification_from_active
#print axioms verification_from_colors
#print axioms verification_from_observations
#print axioms verification_from_places
#print axioms verification_from_analytic
#print axioms verification_from_work
#print axioms verification_from_problem
#print axioms verification_from_frontier
#print axioms verification_from_remaining
#print axioms verification_from_estimates
#print axioms verification_from_data
#print axioms verification_from_witnesses
#print axioms exact_geometry
#print axioms verification_iff
#print axioms conditional_verification

end ConcreteF
