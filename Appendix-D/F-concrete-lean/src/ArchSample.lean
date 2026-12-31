import ArchTwo

/-! An explicit rational rectangle for the two affine contractions. -/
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

open JointWindow (UnitVector Across)
open ConcreteF.TriEnergy.Tree (equalLaw equalLaw_law)
variable {L M N : ℕ} {F G : ℕ → T.Point → ℝ}

def sample (N i j : ℕ) : ℚ := (j:ℚ)/(N:ℚ)^i
def tailStep (N i : ℕ) := (N-1)*N^i

theorem sample_small (hn : 0 < N) (hm : 0 < M) {i j : ℕ} (hi : i < M) (hj : j < length N M) :
    Short (length N M + 1) (sample N i j) := by
  have le : N^i ≤ length N M :=
    (Nat.pow_le_pow_right hn hi.le).trans (Nat.le_mul_of_pos_left _ hm)
  simpa only [sample,Nat.cast_pow] using (Short.nat hj.le).div (Short.nat le)

theorem sample_bounded {i j : ℕ} (hn : 0 < N) (hj : j < length N M) :
    |sample N i j| ≤ length N M := by
  have ge : (1:ℚ) ≤ N := Nat.one_le_cast.mpr hn
  rw [sample,abs_of_nonneg (by positivity)]
  exact (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ ge)).trans (Nat.cast_le.mpr hj.le)

theorem tail_bound (hn : 0 < N) (i : ℕ) (hi : i < M) : tailStep N i ≤ N^M :=
  (Nat.mul_le_mul_right _ (Nat.sub_le N 1)).trans ((pow_succ' _ _).symm.le.trans
    (Nat.pow_le_pow_right hn hi))

theorem front_step (_hn : 0 < N) (r : Groundˣ) (hr : r.val = (N:Ground)⁻¹) (T : Table Ground)
    (i j : ℕ) :
    shift T (rowOp 0 0 r) (front T (sample N i j)) = front T (sample N (i+1) (j+0)) := by
  rw [front,←dilate_unit,←dilate_mul,front]
  congr 1
  simp only [hr,sample,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_mul,pow_succ,Nat.add_zero]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem rear_step (hn : 0 < N) (r : Groundˣ) (hr : r.val = (N:Ground)⁻¹) (T : Table Ground)
    (i j : ℕ) :
    shift T (rowOp (-1) 1 r) (rear T (sample N i j)) =
      rear T (sample N (i+1) (j+tailStep N i)) := by
  rw [rear,←dilate_unit,←dilate_mul,rear]
  congr 1
  have nz : (N:Ground) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [hr,sample,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_one,pow_succ,tailStep,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hn,Nat.cast_one]
  field_simp
  ring

#print axioms rear_step
end ConcreteF.Windows.Arch

