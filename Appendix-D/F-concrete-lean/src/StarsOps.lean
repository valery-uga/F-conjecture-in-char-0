import StarsLone
import CRTSmall

/-! # Arithmetic depth and coordinate changes for the paired probes -/

open scoped Classical
open ConcreteF.Motions
noncomputable section
namespace ConcreteF.Stars

variable {k : Type*} [Field k] {N b : ℕ} {w : k} {x y z : RatFunc k}

theorem factor_depth (w : k) (i : Fin N) : RatFunc.C (factor k i) ∈ opSet w N := by
  rw [factor,map_natCast]
  exact opSet_mono _ i.isLt (CRT.nat_depth _ _)

theorem scaled_depth (hx : x ∈ opSet w b) (hy : y ∈ opSet w b) (i j : Fin N) :
    scaled x y i j ∈ opSet w (b+N+3) := by
  rw [scaled,ray,map_div₀]
  refine opSet_add (opSet_mono _ (by omega) hx) (opSet_mul ?_ ?_)
  · exact opSet_mono _ (by omega) (opSet_div (factor_depth w j) (factor_depth w i))
  · exact opSet_mono _ (by omega) (opSet_sub hy hx)

theorem probe_depth (hx : x ∈ opSet w b) (hy : y ∈ opSet w b) (i : Fin N) :
    probe x y i ∈ opSet w (b+N+3) := by
  refine opSet_add (opSet_mono _ (by omega) hx) (opSet_mul ?_ ?_)
  · exact opSet_mono _ (by omega) (factor_depth w i)
  · exact opSet_mono _ (by omega) (opSet_sub hy hx)

theorem marks_depth (hx : x ∈ opSet w b) (hy : y ∈ opSet w b) (hz : z ∈ opSet w b)
    (N : ℕ) : marks x y z N ⊆ opSet w (b+N+3) := by
  refine Finset.insert_subset (opSet_mono _ (by omega) hx) ?_
  intro r hr
  rcases Finset.mem_union.mp hr with h|h
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact scaled_depth hx hy i j
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact scaled_depth hx hz i j

theorem marks_card (x y z : RatFunc k) (N : ℕ) :
    (marks x y z N).card ≤ 2*N^2+1 := by
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_)
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,sq,two_mul]

theorem sample_depth (hx : x ∈ opSet w b) (hy : y ∈ opSet w b) (hz : z ∈ opSet w b)
    (s : Finset (Fin N)) : insert x (sample x y z s) ⊆ opSet w (b+N+3) := by
  refine Finset.insert_subset (opSet_mono _ (by omega) hx) ?_
  intro r hr
  rcases Finset.mem_union.mp hr with h|h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact probe_depth hx hy i
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact probe_depth hx hz i

variable [CharZero k]

theorem factor_ne (k : Type*) [Field k] [CharZero k] (i : Fin N) : factor k i ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)

theorem factor_inj (k : Type*) [Field k] [CharZero k] :
    Function.Injective (factor (N:=N) k) := by
  intro i j h
  exact Fin.ext (Nat.succ.inj (Nat.cast_injective (R := k) h))

theorem scaled_injective (hne : y ≠ x) (i : Fin N) :
    Function.Injective (scaled x y i) := by
  intro j l he
  have h := RatFunc.C_injective
    (mul_right_cancel₀ (sub_ne_zero.mpr hne) (add_left_cancel (show x + _ = x + _ from he)))
  exact factor_inj k ((div_left_inj' (factor_ne k i)).mp h)

def dilate (x : RatFunc k) (i : Fin N) : Posn k :=
  motion 1 0 (Units.mk0 (RatFunc.C (factor k i)) ((map_ne_zero _).mpr (factor_ne k i)))
    (x - RatFunc.C (factor k i)*x)

theorem dilate_depth (hx : x ∈ opSet w b) (i : Fin N) :
    small w (b+N+2) (dilate x i) := by
  unfold dilate
  apply small_motion
  · rw [Units.val_one,map_one]; exact opSet_one _ _
  · rw [map_zero]; exact opSet_zero _ _
  · exact opSet_mono _ (by omega) (factor_depth w i)
  · refine opSet_sub (opSet_mono _ (by omega) hx)
      (opSet_mul (opSet_mono _ (by omega) (factor_depth w i)) (opSet_mono _ (by omega) hx))

theorem dilate_apply (x y : RatFunc k) (i : Fin N) :
    dilate x i y = probe x y i := by
  simp only [dilate,motion_apply,sub_one_zero,Units.val_mk0,probe,ray]
  ring

theorem dilate_inv_center (x : RatFunc k) (i : Fin N) : (dilate x i)⁻¹ x = x := by
  change (dilate x i).symm x = _
  apply (dilate x i).symm_apply_eq.mpr
  simp [dilate_apply,probe,ray]

theorem dilate_inv_probe (x y : RatFunc k) (i j : Fin N) :
    (dilate x i)⁻¹ (probe x y j) = scaled x y i j := by
  change (dilate x i).symm _ = _
  apply (dilate x i).symm_apply_eq.mpr
  rw [dilate_apply]
  have h : RatFunc.C (factor k i) ≠ 0 := (map_ne_zero _).mpr (factor_ne k i)
  unfold scaled probe ray
  rw [map_div₀,add_sub_cancel_left,← mul_assoc,mul_div_cancel₀ _ h]

theorem dilate_inv_self (x y : RatFunc k) (i : Fin N) :
    (dilate x i)⁻¹ (probe x y i) = y := by
  rw [dilate_inv_probe,scaled,ray,div_self (factor_ne k i),map_one,one_mul,add_sub_cancel]

#print axioms marks_depth
#print axioms marks_card
#print axioms dilate_depth
#print axioms dilate_inv_probe
end ConcreteF.Stars
