import FRPoleTransport
import Table

/-!
# The affine transformations used on the constant probes

The forward transformation sends 0,1 to a,b, respectively, and fixes t.
The inverse gives precisely the ratio of constants used by goodRatio.
-/

open scoped Classical BigOperators
open ConcreteF.Motions RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.Final.PoleData

variable {k : Type*} [Field k]

def affine (a b : k) (e : a ≠ b) : Posn k :=
  motion (Units.mk0 (b-a)⁻¹ (inv_ne_zero (sub_ne_zero.mpr e.symm))) (-a/(b-a))
    (Units.mk0 (RatFunc.C (b-a)) ((map_ne_zero _).mpr (sub_ne_zero.mpr e.symm))) (RatFunc.C a)

/-- Depth overhead of the reparametrization on the group core. -/
theorem affine_small {a b w : k} {d : ℕ} (e : a ≠ b)
    (ha : RatFunc.C a ∈ opSet w d) (hb : RatFunc.C b ∈ opSet w d) :
    small w (d+3) (affine a b e) := by
  have hd : RatFunc.C (b-a) ∈ opSet w (d+1) := by
    rw [map_sub]; exact opSet_sub hb ha
  apply small_motion
  · simp only [Units.val_mk0,map_inv₀]
    exact opSet_mono w (Nat.le_succ _) (opSet_inv hd)
  · rw [map_div₀,map_neg]
    exact opSet_mono w (Nat.le_succ _) (opSet_div (opSet_neg ha) hd)
  · exact opSet_mono w (show d+1 ≤ d+3 by omega) hd
  · exact opSet_mono w (by omega) ha

theorem affine_on_constants (a b : k) (e : a ≠ b) (t : k) :
    affine a b e (RatFunc.C t) = RatFunc.C (a + (b-a)*t) := by
  simp only [affine,motion_apply,sub_const,Units.val_mk0,map_add,map_mul]

theorem affine_inverse_constant (a b : k) (e : a ≠ b) (t : k) :
    (affine a b e)⁻¹ (RatFunc.C t) = RatFunc.C ((t-a)/(b-a)) := by
  apply (affine a b e).injective
  refine ((affine a b e).apply_symm_apply _).trans ?_
  rw [affine_on_constants, mul_div_cancel₀ _ (sub_ne_zero.mpr e.symm)]
  congr 1
  ring

theorem affine_X (a b : k) (e : a ≠ b) : affine a b e RatFunc.X = RatFunc.X := by
  have h : RatFunc.C (b-a) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr e.symm)
  simp only [affine,motion_apply,sub_var,Units.val_mk0,map_inv₀,map_div₀,map_neg]
  field_simp
  ring

theorem affine_inverse_X (a b : k) (e : a ≠ b) :
    (affine a b e)⁻¹ RatFunc.X = RatFunc.X := by
  apply (affine a b e).injective
  exact ((affine a b e).apply_symm_apply _).trans (affine_X a b e).symm

theorem allActive_of_paint {A : Type*} (p : Paint) (c : A → Fin 4)
    (h : allActive (p.val ∘ c)) : allActive c := by
  have hit (d : Fin 4) (hd : d ≠ 0) : ∃ j, c j = d := by
    have ne : p.val d ≠ 0 := fun e => hd (p.val.injective (e.trans p.property.symm))
    have yes : ∃ j, (p.val ∘ c) j = p.val d := by
      rcases (show p.val d = 1 ∨ p.val d = 2 ∨ p.val d = 3 by omega) with e|e|e
      · rw [e]; exact h.1
      · rw [e]; exact h.2.1
      · rw [e]; exact h.2.2
    obtain ⟨j,hj⟩ := yes
    exact ⟨j,p.val.injective hj⟩
  exact ⟨hit 1 (by decide), hit 2 (by decide), hit 3 (by decide)⟩

#print axioms affine_small
#print axioms affine_inverse_constant
#print axioms affine_inverse_X
end ConcreteF.Final.PoleData
