import WalkChart

/-! Exit points for a weak regularity certificate after the change to the pole coordinates. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch.Walk
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}
variable {a e z h s₀ : ℚ}
open NumberField ConcreteF.CRT ConcreteF.Windows.Arch.Dom
variable {D L M N : ℕ} {i : ℤ}

open scoped BigOperators
variable {k : ℚ} {z₀ : Pair} {m' : ℕ}

variable {f g : ℚ} {χ : R → Fin 4} {Z : Finset ℚ}
variable {l S : ℕ}
open Mesh
open RationalSections.LabelHeight (runs lin sub_const)
open ConcreteF.SecondChart (sec timesX)
variable {c₀ c₁ : ℚ} {U V : Dom.Pair} {ν : InfinitePlace Ground}

def axis (a : ℚ) : R := (a:R)*X

theorem axis_image (s c a : ℚ) : chartOf s c (axis a) = (a:R) := by
  have v := chart_linear s c (a,0)
  simpa [affinePt,lin,axis,project] using v

theorem axis_mem (ha : Short d a) : axis a ∈ plane d := by
  refine Finset.mem_image.mpr ⟨((a:Ground),0),(mem_points _).mpr ⟨ha.cast,?_⟩,?_⟩
  · rw [map_zero]; exact opSet_zero _ _
  simp [axis,sec,lin]

theorem affine_mem (h : Light d U) : affinePt U ∈ plane d :=
  Finset.mem_image.mpr ⟨_,(mem_points ((U.1:Ground),(U.2:Ground))).mpr ⟨h.1.cast,h.2.cast⟩,rfl⟩

theorem constant_term {x y a b : Ground} (e : lin x y = lin a b) : y = b :=
  congrArg Prod.snd (Two.sec_injective (a₁:=(x,y)) (a₂:=(a,b)) e)

theorem off_axis (h : U.2 ≠ 0) : ¬runs (0:R) (X-0) (affinePt U) := by
  rintro ⟨z,hz⟩
  have e : lin (U.1:Ground) U.2 = lin z 0 := by simpa [affinePt,lin] using hz
  exact h (by exact_mod_cast constant_term e)

theorem off_side (h : U.2 ≠ 0) (ne : a ≠ e) :
    ¬runs (axis a) (affinePt U - axis a) (axis e) := by
  rintro ⟨z,eq⟩
  have linEq : lin (e:Ground) 0 =
      lin ((a:Ground)+z*(U.1-a)) (z*U.2) := by
    simp only [axis,affinePt,lin,map_zero,map_add,map_sub,map_mul,map_ratCast] at eq ⊢
    rw [add_zero,eq]
    ring
  have b : (U.2:Ground) ≠ 0 := by exact_mod_cast h
  have zero := (mul_eq_zero.mp (constant_term linEq).symm).resolve_right b
  rw [zero,map_zero,zero_mul,add_zero] at eq
  have ea := mul_right_cancel₀ RatFunc.X_ne_zero eq
  exact ne (by exact_mod_cast ea.symm)

theorem bp_ne (range : Dom.Range M c₀) : (basePt c₀).2 ≠ 0 :=
  mul_ne_zero (by linarith only [range.lo]) (sub_ne_zero.mpr range.lo.ne)

theorem shift_ne (cfg : Path s₀ M L N) (r : Record M L d) :
    (basePt r.pole + r.shift).2 ≠ 0 := by
  have p : (0:ℚ) < M := by exact_mod_cast ((by decide : 0 < 100).trans_le cfg.big)
  have m : M ≤ L := by have := cfg.room; omega
  have pl : (0:ℚ) < L := Nat.cast_pos.mpr cfg.lm
  have small : |r.shift.2| ≤ (M:ℚ)⁻¹/100 :=
    r.close.2.trans (div_le_div_of_nonneg_right (inv_anti₀ p (Nat.cast_le.mpr m)) (by norm_num))
  have rh := r.legal
  have high : (M:ℚ)⁻¹ ≤ r.pole-1 :=
    (inv_le_iff_one_le_mul₀ p).mpr (by rw [mul_comm]; exact rh.gap)
  have gap := le_mul_of_one_le_left (sub_nonneg.mpr rh.lo.le) rh.lo.le
  change r.pole*(1-r.pole)+r.shift.2 ≠ 0
  exact ne_of_lt (by linarith only [gap,high,small,le_abs_self r.shift.2,inv_pos.mpr p])

#print axioms shift_ne
end ConcreteF.Windows.Arch.Walk

