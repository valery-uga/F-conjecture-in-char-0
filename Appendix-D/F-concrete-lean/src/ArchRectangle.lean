import ArchMean

/-! A rational affine sample with small boundary under two dilations. -/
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

def length (N M : ℕ) := M*N^M

def rectangle (T : Table Ground) (N M : ℕ) (V : ℕ → ℕ → T.Point → ℝ) :=
  avg T M (fun i => avg T (length N M) (V i))

variable {V V' : ℕ → ℕ → T.Point → ℝ}

theorem rect_unit (hn : 0 < N) (hm : 0 < M) (f : ∀ i j, UnitVector T (V i j)) :
    UnitVector T (rectangle T N M V) :=
  avg_unit hm (fun i => avg_unit (Nat.mul_pos hm (pow_pos hn _)) (f i))

theorem rect_drift (hn : 0 < N) (hm : 0 < M)
    (f : ∀ i j, UnitVector T (V i j)) (k : ℕ → ℕ)
    (bound : ∀ i < M, k i ≤ N^M)
    (move : ∀ i j, shift T m (V i j) = V (i+1) (j+k i)) :
    rootNorm T (shift T m (rectangle T N M V) - rectangle T N M V) ≤ 4*loss M := by
  have hl : 0 < length N M := Nat.mul_pos hm (pow_pos hn _)
  let F := fun i => avg T (length N M) (V i)
  let G := fun i => avg T (length N M) (fun j => V (i+1) (j+k i))
  have fg : ∀ i, UnitVector T (F i) := fun i => avg_unit hl (f i)
  have gg : ∀ i, UnitVector T (G i) := fun i => avg_unit hl (fun j => f _ _)
  have jump (i) (hi : i < M) : rootNorm T (G i - F (i+1)) ≤ 2/(M:ℝ) := by
    refine (avg_shift hl (f (i+1)) (k i)).trans ?_
    have e : (k i : ℝ) ≤ (N:ℝ)^M := by exact_mod_cast bound i hi
    rw [length,Nat.cast_mul,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2) |>.trans_eq rfl
      |> fun x => mul_le_mul_of_nonneg_right x (Nat.cast_nonneg M)).trans_eq (by ring)
  have eq : shift T m (rectangle T N M V) = avg T M G := by
    simp only [rectangle,avg,shift_mix,move,G]
  rw [eq]
  have other := fun i => fg (i+1)
  have a := avg_dist hm gg other jump
  have b := avg_shift hm fg 1
  refine (rootNorm_triangle T (avg_unit hm gg).finite (avg_unit hm other).finite
    (avg_unit hm fg).finite).trans ((add_le_add a b).trans_eq ?_)
  rw [loss,div_eq_mul_inv,div_eq_mul_inv,Nat.cast_one]
  ring

theorem rect_lower (hn : 0 < N) (hm : 0 < M) (u : T.Point)
    (b : ∀ i < M, ∀ j < length N M, ε ≤ V i j u + V' i j u) :
    ε ≤ rectangle T N M V u + rectangle T N M V' u := by
  have hl : 0 < length N M := Nat.mul_pos hm (pow_pos hn _)
  have a := equalLaw_law hm
  have c := equalLaw_law hl
  unfold rectangle avg mix
  rw [←wgt_add]
  refine (a.const ε).symm.le.trans (wgt_mono a.nn fun i => ?_)
  rw [←wgt_add]
  exact (c.const ε).symm.le.trans (wgt_mono c.nn fun j => b i.val i.isLt j.val j.isLt)

#print axioms rect_drift
end ConcreteF.Windows.Arch

