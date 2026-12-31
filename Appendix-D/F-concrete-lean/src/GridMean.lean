import GridMap

/-! Uniform comparison on two rational grids, including the exact square of the side-length ratio. -/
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

def factor (M : ℕ) : ℝ := (3*(M+4)*(M:ℝ))^2

theorem factor_nn (M) : 0 ≤ factor M := sq_nonneg _

theorem inner_ne (hn : 0 < n) (hl : 0 < L) : (inner n L).Nonempty := by
  rw [←Finset.card_pos,inner,card_square (Nat.mul_pos hn hl)]
  positivity

theorem card_compare (hn : 0 < n) (hm : 0 < m') (hl : 0 < L) (bound : m' ≤ M*n) :
    ((outer M m' L).card:ℝ) ≤ factor M * (inner n L).card := by
  rw [inner,outer,card_square (Nat.mul_pos hn hl),card_square (Nat.mul_pos hm hl)]
  have j : 1 ≤ (M+4)*m' := Nat.mul_pos (by omega) hm
  have step : 2*((M+4)*m')+1 ≤ 3*(M+4)*M*(2*n+1) := by
    calc
      _ ≤ 3*((M+4)*m') := by omega
      _ ≤ 3*((M+4)*(M*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
      _ = 3*(M+4)*M*n := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  unfold factor
  exact_mod_cast (Nat.pow_le_pow_left step 2).trans_eq (mul_pow _ _ _)

theorem one_grid (hn : 0 < n) (hm : 0 < m') (hl : 0 < L) (bound : m' ≤ M*n)
    (le : k ≤ M) (eq : (m':ℚ)*k = n) (b : Pair) (small : Fits (4*radius L) b)
    (hit : (∃ j : ℤ, (j:ℚ) = m'*b.1) ∧ (∃ j : ℤ, (j:ℚ) = m'*b.2))
    {F : Pair → ℝ} (nn : ∀ z, 0 ≤ F z) :
    (𝔼 z ∈ inner n L, F (shiftBy k b z)) ≤ factor M * 𝔼 z ∈ outer M m' L, F z := by
  have pk : 0 < k := pos_of_mul_pos_right (eq.symm ▸ (Nat.cast_pos.mpr hn)) (Nat.cast_nonneg _)
  have sub : (inner n L).image (shiftBy k b) ⊆ outer M m' L := by
    intro z hz
    obtain ⟨z,mem,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x,y⟩ := (mem_square (Nat.mul_pos hn hl)).mp mem
    exact (mem_square (Nat.mul_pos hm hl)).mpr
      ⟨line_map hn hm hl le eq x small.1 hit.1, line_map hn hm hl le eq y small.2 hit.2⟩
  have v := Finset.sum_le_sum_of_subset_of_nonneg (f:=F) sub (fun i _ _ => nn i)
  rw [Finset.sum_image (inject pk b).injOn] at v
  have pin : (0:ℝ) < (inner n L).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (inner_ne hn hl))
  have pout : (0:ℝ) < (outer M m' L).card := by
    rw [outer,card_square (Nat.mul_pos hm hl)]; positivity
  rw [Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,←mul_div_assoc,
    div_le_div_iff₀ pin pout]
  exact (mul_le_mul v (card_compare hn hm hl bound) pout.le (Finset.sum_nonneg fun z _ => nn z)).trans_eq
    (by ring)

#print axioms one_grid
end ConcreteF.Windows.Arch.Dom

