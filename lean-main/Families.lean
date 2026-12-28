import ModuliFacts
import PullbackDegree

/-!
# The family of §3.2 and the geometric part of the height calculation

We use separatedness twice. First it makes the extension independent of
all choices, then it upgrades the four-point computation on general
parameters to an equality of scheme morphisms on the whole line.
-/

open CategoryTheory AlgebraicGeometry Filter
open scoped Classical Polynomial
open RationalSections.LabelHeight RationalSections.Configuration
noncomputable section
namespace ZeroMain.Space

universe u
variable {K : Type*} [Field K] {L : Type u} [Field L]
variable {A : Type} {M : Space L A}
variable {x : A → RatFunc L} {f g : M.Curve}

theorem Realizes.unique [Infinite L] (hf : M.Realizes x f) (hg : M.Realizes x g) : f = g := by
  apply Subtype.ext
  apply eq_of_cofinite (canonicalLine L).atPoint (canonicalLine L).dense M.toBase (f.property.trans g.property.symm)
  filter_upwards [hf, hg] with r a b
  obtain ⟨_, h⟩ := a.2
  obtain ⟨_, k⟩ := b.2
  exact h.trans k.symm

theorem existsUnique_family [Infinite L] (geom : M.StandardFacts)
    (hx : Function.Injective x) : ∃! f : M.Curve, M.Realizes x f := by
  obtain ⟨f, hf⟩ := geom.extend x hx
  exact ⟨f, hf, fun _ hg => hg.unique hf⟩

/-- c_x is a section of the map to the four-pointed moduli space.
In particular, the class used below has multiplicity one on its image. -/
theorem Realizes.section_of_normalized [Infinite L] (hf : M.Realizes x f)
    (four : M.FourPoint) {i j k : A} (hi : x i = 0) (hj : x j = 1)
    (hk : x k = RatFunc.X) :
    ∃ π : M.X ⟶ P1 L, f.val ≫ π = 𝟙 _ ∧ IsClosedImmersion f.val := by
  have ij : i ≠ j := fun h => zero_ne_one (hi.symm.trans ((congrArg x h).trans hj))
  have ik : i ≠ k := fun h =>
    RatFunc.X_ne_zero (hk.symm.trans ((congrArg x h.symm).trans hi))
  have jk : j ≠ k := by
    intro h
    have e := hk.symm.trans ((congrArg x h.symm).trans hj)
    have e' : (Polynomial.X : L[X]) = 1 := by
      apply RatFunc.algebraMap_injective L
      rw [RatFunc.algebraMap_X, map_one, e]
    simpa using congrArg Polynomial.natDegree e'
  let π := four.forget i j k ij ik jk
  have baseEq : π ≫ (canonicalLine L).toBase = M.toBase := four.over i j k ij ik jk
  have eq : f.val ≫ π = 𝟙 _ := by
    apply eq_of_cofinite (canonicalLine L).atPoint (canonicalLine L).dense (canonicalLine L).toBase
    · rw [Category.assoc, baseEq, f.property, Category.id_comp]
    filter_upwards [hf] with r hr
    obtain ⟨hinj, h⟩ := hr.2
    rw [← Category.assoc, h, Category.comp_id]
    have h₀ : RatFunc.eval (RingHom.id L) r (x i) = 0 := by rw [hi, RatFunc.eval_zero]
    have h₁ : RatFunc.eval (RingHom.id L) r (x j) = 1 := by rw [hj, RatFunc.eval_one]
    refine (four.normalized i j k ij ik jk _ hinj h₀ h₁).trans ?_
    rw [hk, RatFunc.eval_X]
  have : IsSeparated (π ≫ (canonicalLine L).toBase) := by rw [baseEq]; infer_instance
  have : IsSeparated π := IsSeparated.of_comp π (canonicalLine L).toBase
  exact ⟨π, eq, closed_of_retraction f.val π eq⟩

namespace Retain
variable {T : PsiIndex A} (q : M.Retain T)

def project (f : M.Curve) : q.target.Curve :=
  ⟨f.val ≫ q.π, by rw [Category.assoc, q.over, f.property]⟩

theorem realizes_project (hf : M.Realizes x f) :
    q.target.Realizes (fun i => x i.val) (q.project f) := by
  filter_upwards [hf] with r hr
  obtain ⟨hinj, h⟩ := hr.2
  refine ⟨fun i => hr.1 i.val, hinj.comp Subtype.val_injective, ?_⟩
  change (canonicalLine L).atPoint r ≫ (f.val ≫ q.π) = _
  rw [← Category.assoc, h, q.forget_smooth]

/-- Computation on the actual parametrization, before any F-decomposition.
Both evaluations of the test use the same numerical pushforward. -/
theorem on_family [IsAlgClosed L] [Infinite L]
    (σ : K →+* L) (y : A → RatFunc K)
    (hf : M.Realizes (fun i => mapRatFunc σ (y i)) f) :
    q.num.test (M.cycle f) = H (T.val.image y) := by
  have pr := q.realizes_project hf
  let kap := q.kap
  obtain ⟨d, P, degree, bound, aff, inf⟩ := kap.pullback (q.project f)
  change q.target.classes.psi (q.num.push (M.cycle f)) = _
  rw [q.functorial]
  refine degree.trans (degree_from_sections σ y T.val (fun i => P (kap.s i))
    (fun i => bound (kap.s i)) ?_ ?_ ?_)
  · obtain ⟨b, hb, e⟩ := inf
    obtain ⟨i, hi⟩ := kap.generated (q.target.atInfinity (q.project f))
    exact ⟨i, by rw [e]; exact mul_ne_zero hb hi⟩
  · intro r
    obtain ⟨b, hb, e⟩ := aff r
    obtain ⟨i, hi⟩ := kap.generated (q.target.atValue (q.project f) r)
    exact ⟨i, by rw [e]; exact mul_ne_zero hb hi⟩
  · filter_upwards [pr] with r hr
    obtain ⟨hx, e⟩ := hr.2
    let z : ↥T.val → L := fun i => atParameter σ r (y i.val)
    have same : q.target.atValue (q.project f) r = q.target.config z hx := Subtype.ext e
    obtain ⟨b, _, ev⟩ := aff r
    obtain ⟨a, _, diff⟩ := kap.difference z hx
    refine ⟨b * a, fun i => ?_⟩
    rw [ev, same, diff, mul_assoc]

end Retain
end ZeroMain.Space
