import RayCountHits
import MoveVertexRay
import Stars

/-!
# Moving the two canonical rays while preserving the amplitudes
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.MoveVertex ConcreteF.Motions
noncomputable section
namespace ConcreteF.RayCount
variable {k H : Type*} [Field k] {w u v : k} {e a b : ℕ}

def g (u v : k) : Posn k :=
  if h : u ≠ v then
    motion (Units.mk0 (v-u)⁻¹ (inv_ne_zero (sub_ne_zero.mpr h.symm)))
      ((-u)/(v-u))
      (Units.mk0 (RatFunc.C (v-u)) ((map_ne_zero _).mpr (sub_ne_zero.mpr h.symm))) 0
  else 1

theorem g_zero (u v : k) : g u v 0 = 0 := by
  unfold g
  split
  · simp only [motion_apply,map_zero,mul_zero,add_zero]
  · rfl

theorem g_ray (u v l a : k) (ne : u ≠ v) :
    g u v (ray ((l-u)/(v-u)) a) = ray l a := by
  have nn : (RatFunc.C (v-u) : RatFunc k) ≠ 0 :=
    (map_ne_zero _).mpr (sub_ne_zero.mpr ne.symm)
  rw [g,dif_pos ne]
  simp only [motion_apply,zero_add,ray,Units.val_mk0,map_mul,map_sub,sub_var,sub_const,
    map_inv₀,map_div₀,map_neg] at *
  field_simp
  ring

theorem g_depth (hu : RatFunc.C u ∈ opSet w e) (hv : RatFunc.C v ∈ opSet w e) :
    small w (e+2) (g u v) := by
  have h : RatFunc.C (v-u) ∈ opSet w (e+1) := by rw [map_sub]; exact opSet_sub hv hu
  unfold g
  split
  · apply small_motion
    · rw [Units.val_mk0,map_inv₀]; exact opSet_inv h
    · rw [map_div₀,map_neg]; exact opSet_div (opSet_neg hu) h
    · rw [Units.val_mk0]; exact opSet_mono _ (Nat.le_succ _) h
    · exact opSet_zero _ _
  · exact small.one _ _

theorem inv_g_ray (u v l a : k) (ne : u ≠ v) :
    (g u v)⁻¹ (ray l a) = ray ((l-u)/(v-u)) a := by
  apply (g u v).injective
  rw [g_ray u v l a ne]
  exact (g u v).apply_symm_apply _

theorem inv_g_zero (u v : k) : (g u v)⁻¹ 0 = 0 := by
  apply (g u v).injective
  rw [g_zero]
  exact (g u v).apply_symm_apply _

variable (T : Table k)

/-- Product embedding for a row of B₁ and a scalar h, into B₂ × H. -/
def lift (H : Type*) (hu : RatFunc.C u ∈ opSet w e) (hv : RatFunc.C v ∈ opSet w e)
    (le : e+2+a+4 ≤ b) :
    T.Rows (T.expand w a) × H ↪ T.Rows (T.expand w b) × H :=
  Function.Embedding.prodMap
     (T.starsInject (Finset.Subset.refl _) (g_depth hu hv) le) (Function.Embedding.refl _)

theorem lift_weight (p : H → ℝ) (hu : RatFunc.C u ∈ opSet w e)
    (hv : RatFunc.C v ∈ opSet w e) (le : e+2+a+4 ≤ b)
    (i : T.Rows (T.expand w a) × H) :
    joint (T.W (T.expand w b)) p (lift T H hu hv le i) =
      joint (T.W (T.expand w a)) p i := rfl

theorem lift_read (hu : RatFunc.C u ∈ opSet w e)
    (hv : RatFunc.C v ∈ opSet w e) (le : e+2+a+4 ≤ b)
    (i : T.Rows (T.expand w a) × H) (z : RatFunc k) :
    T.χ (T.expand w b) (lift T H hu hv le i).1 z =
      T.χ (T.expand w a) i.1 ((g u v)⁻¹ z) :=
  T.starsInject_read (Finset.Subset.refl _) (g_depth hu hv) le i.1 z

theorem lift_ray (hu : RatFunc.C u ∈ opSet w e)
    (hv : RatFunc.C v ∈ opSet w e) (le : e+2+a+4 ≤ b)
    (i : T.Rows (T.expand w a) × H) (l s : k) (ne : u ≠ v) :
    T.χ (T.expand w b) (lift T H hu hv le i).1 (ray l s) =
      T.χ (T.expand w a) i.1 (ray ((l-u)/(v-u)) s) := by
  rw [lift_read,inv_g_ray u v l s ne]

theorem lift_zero (hu : RatFunc.C u ∈ opSet w e)
    (hv : RatFunc.C v ∈ opSet w e) (le : e+2+a+4 ≤ b)
    (i : T.Rows (T.expand w a) × H) :
    T.χ (T.expand w b) (lift T H hu hv le i).1 0 =
      T.χ (T.expand w a) i.1 0 := by
  rw [lift_read,inv_g_zero]

#print axioms g_ray
#print axioms g_depth
#print axioms lift_weight
#print axioms lift_ray
#print axioms lift_zero
end ConcreteF.RayCount
