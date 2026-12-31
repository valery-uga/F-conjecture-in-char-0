import WalkDivision

/-! One denominator puts the required multiples of either return shift inside the two windows. -/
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
variable {c₀ c₁ : ℚ} {U V : Dom.Pair}
open JointWindow (Across)

def limit (w : ℕ) : ℚ := ((w:ℚ)+4)^2

theorem fits_mono {x y : ℚ} (f : Fits x U) (xy : x ≤ y) : Fits y U :=
  ⟨f.1.trans xy,f.2.trans xy⟩

theorem fits_sum {x y : ℚ} (f : Fits x U) (g : Fits y V) : Fits (x+y) (U+V) :=
  ⟨(abs_add_le _ _).trans (add_le_add f.1 g.1),(abs_add_le _ _).trans (add_le_add f.2 g.2)⟩

theorem fits_diff {x y : ℚ} (f : Fits x U) (g : Fits y V) : Fits (x+y) (U-V) :=
  ⟨(abs_sub _ _).trans (add_le_add f.1 g.1),(abs_sub _ _).trans (add_le_add f.2 g.2)⟩

theorem fits_mul (z : ℚ) {x : ℚ} (f : Fits x U) : Fits (|z| * x) (z • U) := by
  simp only [Fits,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left f.1 (abs_nonneg _),mul_le_mul_of_nonneg_left f.2 (abs_nonneg _)⟩

theorem fits_part {z x : ℚ} (f : Fits x U) (nz : 0 ≤ z) (one : z ≤ 1) : Fits x (z • U) :=
  fits_mono (fits_mul z f) (mul_le_of_le_one_left ((abs_nonneg _).trans f.1)
    ((abs_of_nonneg nz).le.trans one))

theorem limit_price (big : primeP ≤ w) : (w:ℚ)*radius (divider w)*limit w ≤ radius w/100 := by
  have b := Within.start (primeP_prime.two_le.trans big) (Nat.le_refl w)
  have h := p100 big
  have a := (b.weaken h).mul b
  have c := (b.add (b.weaken (by omega : 4 ≤ w))).pow (b.weaken (by omega : 2 ≤ w))
  have hw : 100*w*(w+4)^2*w ≤ divider w :=
    (((a.mul c).mul b).pay (by omega)).trans (E_le_jump _ _)
  have high : 100*(w:ℚ)*(w+4)^2*w ≤ divider w := by exact_mod_cast hw
  have hp := primeP_prime.pos.trans_le big
  have hd := divider_pos big
  unfold radius limit
  field_simp
  linarith only [high]

theorem small_step (big : primeP ≤ w) (iw : j ≤ w) (a' : |a| ≤ radius (divider w))
    (f : Fits (limit w) U) : Fits (radius w / 100) (((j:ℚ)*a) • U) := by
  have l : |(j:ℚ)*a| ≤ (w:ℚ)*radius (divider w) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (Nat.cast_le.mpr iw) a' (abs_nonneg _) (Nat.cast_nonneg _)
  exact fits_mono (fits_mul _ f) ((mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans (limit_price big))

theorem plus_small (_big : primeP ≤ w) (Lw : L ≤ w) (lp : 0 < L) :
    radius w/100 ≤ radius L/100 :=
  div_le_div_of_nonneg_right (inv_anti₀ (by exact_mod_cast lp : (0:ℚ) < L) (Nat.cast_le.mpr Lw))
    (by norm_num)

#print axioms small_step
end ConcreteF.Windows.Arch.Walk

