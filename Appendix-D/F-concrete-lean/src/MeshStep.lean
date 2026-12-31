import MeshPath

/-! Both coordinates of a neighboring partner lie in the inner one-hundredth of the activity ball. -/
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
namespace ConcreteF.Windows.Arch.Mesh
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

variable {c₀ c₁ : ℚ} {j₀ : Bool}

theorem offset_short (ha : Short d c₀) (hb : Short d c₁) (hz : Short d z) (y : Bool) :
    Light (d+5) (offsetAt c₀ c₁ y z) := by
  have h := bit_short y d
  have v : Short (d+4) (change c₀ c₁ y z) :=
    ((((Short.one d).sub h).sub (hz.mono (Nat.le_succ _))).mul
      ((hb.sub ha).mono (Nat.le_succ _))).div ((ha.sub h).mono (Nat.le_add_right _ 2))
  exact ⟨v.mono (Nat.le_succ _),v.mul ((hb.sub h).mono (Nat.le_add_right _ 3))⟩

theorem range_bit (hc : Dom.Range M c₀) (y : Bool) :
    0 < c₀-bit y ∧ |c₀-bit y| ≤ M ∧ |(c₀-bit y)⁻¹| ≤ M := by
  have a : 0 ≤ bit y ∧ bit y ≤ 1 := by cases y <;> norm_num [bit]
  have h : 0 < c₀-bit y := by linarith only [hc.lo,a]
  have b := hc.gap.trans (mul_le_mul_of_nonneg_left
    (by linarith only [a] : c₀-1 ≤ c₀-bit y) (Nat.cast_nonneg _))
  rw [abs_inv,abs_of_pos h]
  exact ⟨h,by linarith only [hc.hi,a],(inv_le_iff_one_le_mul₀ h).mpr b⟩

theorem step_size (cfg : Path s₀ M L N) (ha : Dom.Range M c₀) (hb : Dom.Range M c₁)
    (step : |c₁-c₀| ≤ (M:ℚ)/N) (hz : |z| ≤ M) (y : Bool) :
    Fits (radius L/100) (offsetAt c₀ c₁ y z) := by
  have m := (Nat.cast_nonneg M : 0 ≤ (M:ℚ))
  have n : (0:ℚ) < N := Nat.cast_pos.mpr cfg.nm
  have l : (0:ℚ) < L := Nat.cast_pos.mpr cfg.lm
  have cap : 100*((M:ℚ)+1)^4*L ≤ N := by exact_mod_cast cfg.fine
  have a : |1-bit y-z| ≤ (M:ℚ)+1 := by
    have r : 0 ≤ bit y ∧ bit y ≤ 1 := by cases y <;> norm_num [bit]
    rw [abs_le] at hz ⊢
    constructor <;> linarith only [r,hz]
  have k : |change c₀ c₁ y z| ≤ ((M:ℚ)+1)*((M+1)/N)*(M+1) := by
    rw [change,div_eq_mul_inv,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul a
      (step.trans (div_le_div_of_nonneg_right (by linarith) n.le)) (abs_nonneg _) (by positivity))
      ((range_bit ha y).2.2.trans (by linarith)) (abs_nonneg _) (by positivity)
  have p : ((M:ℚ)+1)*((M+1)/N)*(M+1)*(M+1) ≤ radius L/100 := by
    unfold radius
    field_simp
    linarith only [cap]
  have h := (le_mul_of_one_le_right (by positivity : (0:ℚ) ≤ (M+1)*((M+1)/N)*(M+1))
    (by linarith : (1:ℚ) ≤ M+1)).trans p
  refine ⟨k.trans h,?_⟩
  change |change c₀ c₁ y z * (c₁-bit y)| ≤ _
  rw [abs_mul]
  exact (mul_le_mul k ((range_bit hb y).2.1.trans (by linarith)) (abs_nonneg _) (by positivity)).trans p

#print axioms step_size
end ConcreteF.Windows.Arch.Mesh

