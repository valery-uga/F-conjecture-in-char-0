import RestrictedPartition
import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# The numerical curve spaces in §3.1

The distinguished mark is `none`. The three names for the other parts of a
partition need not be canonical. Repetitions in the set of generators do
not affect its cone. The inputs here are the usual numerical classes and
Lemmas 3.1 and 3.2. In particular no height occurs in these inputs.
-/

noncomputable section
namespace ZeroMain

open RationalSections.LabelHeight
open scoped Classical

universe u
variable {A : Type*}

/-- The numerical space N₁, the F-curve classes, and intersection against
the cotangent line at the root. The last field is Lemma 3.2. -/
structure CurveClasses (A : Type*) where
  N₁ : Type u
  [add : AddCommGroup N₁]
  [moduleReal : Module ℝ N₁]
  F : RootedPartition A → N₁
  psi : N₁ →ₗ[ℝ] ℝ
  psi_F : ∀ c, psi (F c) = if rootSingleton c then 1 else 0

attribute [instance] CurveClasses.add CurveClasses.moduleReal

namespace CurveClasses
variable (M : CurveClasses A)

/-- The ordinary real F-cone in N₁, with no symmetry requirement. -/
def FCone : PointedCone ℝ M.N₁ := PointedCone.hull ℝ (Set.range M.F)

/-- Intersection with a linear functional is nonnegative on the cone
if it is nonnegative on every F-curve. -/
theorem nonneg_of_mem (D : M.N₁ →ₗ[ℝ] ℝ) (hD : ∀ c, 0 ≤ D (M.F c))
    {v : M.N₁} (hv : v ∈ M.FCone) : 0 ≤ D v := by
  change v ∈ Submodule.span {r : ℝ // 0 ≤ r} (Set.range M.F) at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact hD c
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  | smul r x _ hx =>
    change 0 ≤ D (r.val • x)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg r.property hx

/-- Lemma 3.1 for the pushforward along the morphism retaining T and ∞. -/
structure Forget (T : PsiIndex A) (R : CurveClasses ↥T.val) where
  push : M.N₁ →ₗ[ℝ] R.N₁
  survives : ∀ c (h : Function.Surjective (restrictColors c T)),
    push (M.F c) = R.F (restricted c T h)
  contracts : ∀ c, ¬ Function.Surjective (restrictColors c T) → push (M.F c) = 0

variable {M} {T : PsiIndex A} {R : CurveClasses ↥T.val}

/-- The intersection test π_T^*ψ_∞ as a functional on the original N₁. -/
def Forget.test (q : M.Forget T R) := R.psi.comp q.push

/-- A part may disappear, or a nonroot label on the root tail may survive.
Both give zero, for different geometric reasons. -/
theorem Forget.on_F (q : M.Forget T R) (c : RootedPartition A) :
    q.test (M.F c) =
      if (fun i => c.val (some i)) '' (T.val : Set A) = ({1,2,3} : Set (Fin 4))
      then 1 else 0 := by
  rw [test, LinearMap.comp_apply]
  by_cases h : Function.Surjective (restrictColors c T)
  · rw [q.survives c h, R.psi_F]
    apply if_congr _ rfl rfl
    rw [active_iff]
    exact ⟨fun hs => ⟨h, hs⟩, fun ⟨_, hs⟩ => hs⟩
  · have no := mt (active_iff c T).mp (fun ⟨yes, _⟩ => h yes)
    rw [q.contracts c h, map_zero, if_neg no]

end CurveClasses
end ZeroMain
