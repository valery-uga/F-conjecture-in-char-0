import GridBox

/-! A change of scale carries the inner grid into the outer grid by an injective affine map. -/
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

def inner (n L : ℕ) := square n (n*L)
def outer (M n L : ℕ) := square ((M+4)*n) (n*L)

def shiftBy (k : ℚ) (b : Pair) (z : Pair) : Pair :=
  (b.1-k*z.1,b.2-k*z.2)
def Fits (r : ℚ) (z : Pair) := |z.1| ≤ r ∧ |z.2| ≤ r

theorem inner_size (hn : 0 < n) (hl : 0 < L) (h : z₀ ∈ inner n L) :
    Fits (radius L) z₀ := by
  have a := (mem_square (Nat.mul_pos hn hl)).mp h
  have eq : (n:ℚ)/(↑(n*L:ℕ)) = radius L := by
    rw [Nat.cast_mul,radius,div_mul_eq_div_div,div_self (by positivity),one_div]
  exact ⟨a.1.1.trans_eq eq,a.2.1.trans_eq eq⟩

theorem outer_size (hn : 0 < n) (hl : 0 < L) (h : z₀ ∈ outer M n L) :
    Fits (((M:ℚ)+4)*radius L) z₀ := by
  have a := (mem_square (Nat.mul_pos hn hl)).mp h
  have eq : (↑((M+4)*n:ℕ):ℚ)/(↑(n*L:ℕ)) = ((M:ℚ)+4)*radius L := by
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,radius,div_mul_eq_div_div,
      mul_div_cancel_right₀ _ (by positivity),div_eq_mul_inv]
  exact ⟨a.1.1.trans_eq eq,a.2.1.trans_eq eq⟩

theorem line_map (hn : 0 < n) (hm : 0 < m') (_hl : 0 < L)
    (le : k ≤ M) (eq : (m':ℚ)*k = n) (hz : onGrid n (n*L) a)
    (small : |e| ≤ 4*radius L) (hit : ∃ j : ℤ, (j:ℚ) = m'*e) :
    onGrid ((M+4)*m') (m'*L) (e-k*a) := by
  have pk : 0 < k := pos_of_mul_pos_right (eq.symm ▸ (Nat.cast_pos.mpr hn)) (Nat.cast_nonneg _)
  obtain ⟨i,hi⟩ := hz.2
  obtain ⟨j,hj⟩ := hit
  constructor
  · have bound := hz.1
    rw [Nat.cast_mul,div_mul_eq_div_div,div_self (by positivity),one_div] at bound
    have price : 0 ≤ radius L := inv_nonneg.mpr (Nat.cast_nonneg _)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,div_mul_eq_div_div,
      mul_div_cancel_right₀ _ (by positivity),div_eq_mul_inv]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos pk]
    exact (add_le_add small (mul_le_mul le bound (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq
      (by unfold radius; ring)
  refine ⟨j*L-i,?_⟩
  rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,hj,hi,Nat.cast_mul,Nat.cast_mul,←eq]
  ring

theorem inject (pk : 0 < k) (b : Pair) : Function.Injective (shiftBy k b) := by
  intro z y h
  have he := Prod.mk.inj h
  exact Prod.ext (mul_left_cancel₀ pk.ne' (sub_right_injective he.1))
    (mul_left_cancel₀ pk.ne' (sub_right_injective he.2))

#print axioms line_map
end ConcreteF.Windows.Arch.Dom

