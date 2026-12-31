import ArchChange

/-! Rational coefficients, their arithmetic depth and their size at every infinite place. -/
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
namespace ConcreteF.Windows.Arch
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

abbrev R := RatFunc Ground

def W (s : ℚ) : R := X + (s:R)
def radius (l : ℕ) : ℚ := (l:ℚ)⁻¹
def Short (d : ℕ) (z : ℚ) := (z:R) ∈ opSet omegaK d

theorem Short.mono (h : Short d z) (le : d ≤ n) : Short n z := opSet_mono _ le h
theorem Short.add (ha : Short d a) (he : Short d e) : Short (d+1) (a+e) := by
  unfold Short; rw [Rat.cast_add]; exact opSet_add ha he
theorem Short.sub (ha : Short d a) (he : Short d e) : Short (d+1) (a-e) := by
  unfold Short; rw [Rat.cast_sub]; exact opSet_sub ha he
theorem Short.mul (ha : Short d a) (he : Short d e) : Short (d+1) (a*e) := by
  unfold Short; rw [Rat.cast_mul]; exact opSet_mul ha he
theorem Short.div (ha : Short d a) (he : Short d e) : Short (d+1) (a/e) := by
  unfold Short; rw [Rat.cast_div]; exact opSet_div ha he
theorem Short.neg (ha : Short d a) : Short (d+1) (-a) := by
  unfold Short; rw [Rat.cast_neg]; exact opSet_neg ha
theorem Short.cast (ha : Short d a) : C (a:Ground) ∈ opSet omegaK d := by
  rw [map_ratCast]; exact ha
theorem Short.zero (d) : Short d 0 := by unfold Short; rw [Rat.cast_zero]; exact opSet_zero _ _
theorem Short.one (d) : Short d 1 := by unfold Short; rw [Rat.cast_one]; exact opSet_one _ _
theorem Short.nat {i : ℕ} (hi : i ≤ d) : Short d i := by
  unfold Short; rw [Rat.cast_natCast]; exact opSet_mono _ hi (CRT.nat_depth _ _)

theorem Short.inv (ha : Short d a) : Short (d+1) a⁻¹ := by
  rw [←one_div]; exact (Short.one _).div ha

theorem var_eq (a : ℚ) : variableAt (a:Ground) = W a := by
  rw [variableAt,map_ratCast,W]

theorem norm_rat (ν : InfinitePlace Ground) (a : ℚ) :
    placeNorm (.inl ν) (a:Ground) = (↑|a| : ℝ) := by
  change ν (a:Ground) = _
  rw [InfinitePlace.map_ratCast,Rat.cast_abs]
  rfl

theorem arch_norm (ν : InfinitePlace Ground) (h : |a| ≤ radius w) :
    placeNorm (.inl ν) (a:Ground) ≤ loss w := by
  rw [norm_rat,loss]
  simpa only [radius,Rat.cast_inv,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr h

theorem radius_pos (big : primeP ≤ d) : 0 < radius d :=
  inv_pos.mpr (Nat.cast_pos.mpr (primeP_prime.pos.trans_le big))

theorem radius_anti (big : primeP ≤ d) (dn : d ≤ n) : radius n ≤ radius d :=
  inv_anti₀ (Nat.cast_pos.mpr (primeP_prime.pos.trans_le big)) (Nat.cast_le.mpr dn)

#print axioms arch_norm
end ConcreteF.Windows.Arch

