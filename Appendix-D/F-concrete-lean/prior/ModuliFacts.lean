import CurveClasses
import Infinity

/-!
# The geometric inputs to Theorem 1.1

All the assumptions about the moduli space are recorded here and in
`CurveClasses`. The schemes and their morphisms are Mathlib objects.
A label set A stands for the pointed set Option A, with root none.
The input spaces are needed only for at least three finite labels.
-/

open CategoryTheory AlgebraicGeometry Filter
open scoped Classical Polynomial
open RationalSections.LabelHeight
noncomputable section
namespace ZeroMain

universe u
variable {L : Type u} [Field L] {A : Type}

/-- A proper pointed moduli space over L with its numerical curve space.
The class of a parametrization denotes the pushforward of [ℙ¹], including
its multiplicity. The map on the smooth locus uses the chart with root ∞. -/
structure Space (L : Type u) [Field L] (A : Type) where
  X : Scheme.{u}
  toBase : X ⟶ base L
  proper : IsProper toBase
  classes : CurveClasses.{u} A
  smooth : ∀ x : A → L, Function.Injective x → (base L ⟶ X)
  smooth_over : ∀ x h, smooth x h ≫ toBase = 𝟙 _
  cycle : {f : P1 L ⟶ X // f ≫ toBase = (canonicalLine L).toBase} → classes.N₁

attribute [instance] Space.proper

namespace Space
variable (M : Space L A)

/-- Morphisms from the parameter scheme over Spec L. -/
abbrev Curve := {f : P1 L ⟶ M.X // f ≫ M.toBase = (canonicalLine L).toBase}

/-- L-valued points of the moduli space. -/
abbrev Point := {x : base L ⟶ M.X // x ≫ M.toBase = 𝟙 _}

def config (x : A → L) (h : Function.Injective x) : M.Point :=
  ⟨M.smooth x h, M.smooth_over x h⟩

def atValue (f : M.Curve) (r : L) : M.Point :=
  ⟨(canonicalLine L).atPoint r ≫ f.val, by rw [Category.assoc, f.property, (canonicalLine L).over]⟩

def atInfinity (f : M.Curve) : M.Point :=
  ⟨infinity L ≫ f.val, by rw [Category.assoc, f.property, infinity_over]⟩

/-- A morphism agrees with the given ordered sections on a dense open
set. At the tested parameters all functions are defined and distinct. -/
def Realizes (x : A → RatFunc L) (f : M.Curve) : Prop :=
  ∀ᶠ r in cofinite,
    (∀ i, (x i).denom.eval₂ (RingHom.id L) r ≠ 0) ∧
    ∃ h : Function.Injective (fun i => RatFunc.eval (RingHom.id L) r (x i)),
      (canonicalLine L).atPoint r ≫ f.val = M.smooth _ h

/-- The extension property of §3.2. Distinct rational sections specify a
smooth pointed curve on an open set. Its map extends across the omitted
points by properness. Only existence is an input. -/
def ExtendsLists : Prop :=
  ∀ x : A → RatFunc L, Function.Injective x → ∃ f : M.Curve, M.Realizes x f

/-- Forgetting to ∞, i, j, k. Only the normalized formula is used. -/
structure FourPoint where
  forget : ∀ i j k : A, i ≠ j → i ≠ k → j ≠ k → (M.X ⟶ P1 L)
  over : ∀ i j k ij ik jk, forget i j k ij ik jk ≫ (canonicalLine L).toBase = M.toBase
  normalized : ∀ i j k ij ik jk (x : A → L) h, x i = 0 → x j = 1 →
    M.smooth x h ≫ forget i j k ij ik jk = (canonicalLine L).atPoint (x k)

/-- A section is evaluated in a chosen basis of each one-dimensional
fiber. Basis changes multiply all coordinates by a common nonzero scalar.
The off-diagonal sᵢⱼ are the sections of Lemma 3.3, and sᵢᵢ may be zero. -/
structure Kapranov where
  Section : Type u
  value : M.Point → Section → L
  s : A × A → Section
  generated : ∀ y, ∃ i, value y (s i) ≠ 0
  difference : ∀ (x : A → L) h, ∃ b : L, b ≠ 0 ∧
    ∀ i : A × A, value (M.config x h) (s i) = b * (x i.1 - x i.2)
  /-- Projection formula and the ordinary description of the pullback
  of a generated line bundle on ℙ¹. In a trivialization as O(d), every
  section is a polynomial of degree ≤ d. Its value at infinity is the
  coefficient of degree d. -/
  pullback : ∀ f : M.Curve, ∃ (d : ℕ) (P : Section → L[X]),
    M.classes.psi (M.cycle f) = (d : ℝ) ∧
    (∀ s, (P s).natDegree ≤ d) ∧
    (∀ r : L, ∃ b : L, b ≠ 0 ∧
      ∀ s, (P s).eval r = b * value (M.atValue f r) s) ∧
    (∃ b : L, b ≠ 0 ∧ ∀ s, (P s).coeff d = b * value (M.atInfinity f) s)

/-- The forgetful morphism for a retained subset T, including its action
on smooth configurations, on parametrized cycles and on F-curves.
The cotangent sections live on the target, after stabilization. -/
structure Retain (T : PsiIndex A) where
  target : Space L ↥T.val
  π : M.X ⟶ target.X
  over : π ≫ target.toBase = M.toBase
  forget_smooth : ∀ (x : A → L) h,
    M.smooth x h ≫ π =
      target.smooth (fun i => x i.val) (Function.Injective.comp h Subtype.val_injective)
  num : M.classes.Forget T target.classes
  functorial : ∀ f : M.Curve, num.push (M.cycle f) =
    target.cycle ⟨f.val ≫ π, by rw [Category.assoc, over, f.property]⟩
  kap : target.Kapranov

/-- The assumptions for one stable label set. There is no assumption
on the existence of separating divisors or on any height equation. -/
structure StandardFacts where
  extend : M.ExtendsLists
  four : M.FourPoint
  retain : ∀ T : PsiIndex A, M.Retain T

end Space
end ZeroMain
