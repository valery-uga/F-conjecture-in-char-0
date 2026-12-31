import GridMean

/-! Scale indices are finite rational labels. Incrementing one exponent preserves the uniform distribution. -/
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
namespace ConcreteF.Windows.Arch.Dom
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
open NumberField ConcreteF.CRT
variable {D L M N : ℕ} {i : ℤ}

open scoped BigOperators
variable {k : ℚ} {z₀ : Pair} {m' : ℕ}

def slopes (d : ℕ) : Finset ℚ :=
  ((opSet omegaK d).preimage (fun t : ℚ => (t:R)) Rat.cast_injective.injOn).filter (0 < ·)
abbrev Ax (d : ℕ) := ↥(slopes d)
abbrev Exps (d : ℕ) := Ax d → Fin 6

theorem mem_slopes : k ∈ slopes d ↔ Short d k ∧ 0 < k := by
  rw [slopes,Finset.mem_filter,Finset.mem_preimage]; rfl

theorem axis_card (big : primeP ≤ d) : (slopes d).card ≤ E d := by
  rw [←Finset.card_image_of_injective _ (Rat.cast_injective (α:=R))]
  refine (Finset.card_le_card ?_).trans (CRT.Lattice.opSet_card_step_E d big)
  intro b hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  exact (mem_slopes.mp ha).1

def inc (i : Ax d) : Equiv.Perm (Exps d) where
  toFun u := Function.update u i (finRotate 6 (u i))
  invFun u := Function.update u i ((finRotate 6).symm (u i))
  left_inv u := by simp
  right_inv u := by simp

def scale (u : Exps d) := ∏ i, (i.val⁻¹) ^ (u i).val

theorem sat (i : Ax d) : (𝔼 u : Exps d, flag (u i = 5)) = 1/6 := by
  rw [expect_coordinate (fun _ => Fin 6) (fun _ => inferInstance) i (fun t => flag (t=5))]
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Finset.sum_eq_single 5]
  · simp
  · intro x _ h; exact flag_false h
  simp

theorem scale_pos (u : Exps d) : 0 < scale u :=
  Finset.prod_pos fun i _ => pow_pos (inv_pos.mpr (mem_slopes.mp i.2).2) _

theorem scale_step (u : Exps d) (i : Ax d) (h : u i ≠ 5) :
    scale (inc i u) * i.val = scale u := by
  have hi := (mem_slopes.mp i.2).2.ne'
  have up : (inc i u i).val = (u i).val+1 := by
    have f : ∀ j : Fin 6, j ≠ 5 → (finRotate 6 j).val = j.val+1 := by decide
    change (Function.update u i (finRotate 6 (u i)) i).val = _
    rw [Function.update_self]
    exact f _ h
  unfold scale
  rw [←Finset.mul_prod_erase _ (fun j => (j.val⁻¹) ^ (inc i u j).val) (Finset.mem_univ i),
      ←Finset.mul_prod_erase _ (fun j => (j.val⁻¹) ^ (u j).val) (Finset.mem_univ i)]
  have rest : ∀ j ∈ Finset.univ.erase i, inc i u j = u j :=
    fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [Finset.prod_congr rfl (fun j hj => congrArg (fun t : Fin 6 => j.val⁻¹ ^ t.val) (rest j hj)),
      up,pow_succ]
  field_simp

#print axioms scale_step
end ConcreteF.Windows.Arch.Dom

