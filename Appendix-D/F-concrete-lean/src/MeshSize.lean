import MeshEnds

/-! Size conditions on the two endpoints, independent of the later mesh. -/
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

structure Start (l D S M : ℕ) : Prop where
  big : primeP ≤ l
  early : D ≤ l
  hugeS : 2*l ≤ S
  order : S ≤ M
  bound : 4*(D+1)*l+1 ≤ M

variable {l S : ℕ}
namespace Start
variable (cfg : Start l D S M)
include cfg

theorem lp : 0 < l := primeP_prime.pos.trans_le cfg.big
theorem sp : 0 < S := (Nat.mul_pos (by decide) cfg.lp).trans_le cfg.hugeS
theorem ms : (1:ℚ) < M := by
  have h := cfg.sp
  have v : 1 < M := by have := cfg.hugeS; have := cfg.lp; have := cfg.order; omega
  exact_mod_cast v

theorem step : 0 < radius S ∧ radius S ≤ radius l/2 ∧ radius l ≤ 1 := by
  have l0 : (0:ℚ) < l := by exact_mod_cast cfg.lp
  have s0 : (0:ℚ) < S := by exact_mod_cast cfg.sp
  have h : 2*(l:ℚ) ≤ S := by exact_mod_cast cfg.hugeS
  refine ⟨inv_pos.mpr s0,?_,inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr cfg.lp)⟩
  exact (inv_anti₀ (by positivity) h).trans_eq (by rw [radius,mul_inv,mul_comm,div_eq_mul_inv])

theorem small_slope (y : Bool) (hz : |z| ≤ D) :
    |slope M y z| ≤ radius l/4 := by
  have lo : (0:ℚ) < l := by exact_mod_cast cfg.lp
  have hi := cfg.ms
  have cap : 4*((D:ℚ)+1)*l+1 ≤ M := by exact_mod_cast cfg.bound
  have y0 : 0 ≤ bit y ∧ bit y ≤ 1 := by cases y <;> norm_num [bit]
  have n : |z+bit y-1| ≤ (D:ℚ)+1 := by
    rw [abs_le] at hz ⊢
    constructor <;> linarith only [hz,y0]
  have e : 0 < (M:ℚ)-bit y := by linarith only [hi,y0]
  rw [slope,abs_div,abs_of_pos e,radius,←one_div]
  field_simp
  linarith only [cap,mul_le_mul_of_nonneg_right n lo.le,y0]

theorem small_move (y : Bool) (hz : |z| ≤ D) :
    |radius S+slope M y z*(radius S-bit y)| ≤ radius l := by
  obtain ⟨sp,le,l1⟩ := cfg.step
  have x : |radius S-bit y| ≤ 2 := by
    rw [abs_le]; cases y <;> norm_num [bit] <;> constructor <;> linarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos sp,abs_mul]
  linarith only [le,mul_le_mul_of_nonneg_left x (abs_nonneg (slope M y z)),cfg.small_slope y hz]

end Start

#print axioms Start.small_move
end ConcreteF.Windows.Arch.Mesh

