import GridScales

/-! One common denominator gives an integral grid at every one of the finitely many scales. -/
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

def meshDepth (d : ℕ) := jump 5 d
def gridCap (d : ℕ) := jump 10 d

theorem short_pow (hz : Short d z) (i : ℕ) : Short (d+i) (z^i) := by
  induction i with
  | zero => rw [pow_zero]; exact Short.one _
  | succ i ih => rw [pow_succ]; exact ih.mul (hz.mono (Nat.le_add_right _ _))

theorem short_prod {I : Type*} {f : I → ℚ} (a : ∀ i, Short d (f i)) (s : Finset I) :
    Short (d+s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Short.one _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    exact ((a i).mono (Nat.le_add_right _ _)).mul ih

theorem scale_short (big : primeP ≤ d) (u : Exps d) :
    Short (E (E d)) (scale u) := by
  have a (i : Ax d) : Short (d+6) (i.val⁻¹ ^ (u i).val) :=
    (short_pow (mem_slopes.mp i.2).1.inv (u i).val).mono (by have := (u i).isLt; omega)
  have hi := big.trans (E.grows d)
  have e := (width_cost big).2.1
  have n : (Finset.univ : Finset (Ax d)).card ≤ E d := by
    rw [Finset.card_univ,Fintype.card_coe]; exact axis_card big
  have paid := (width_cost hi).2.1
  have l := p100 big
  exact (short_prod a _).mono (by omega)

theorem scale_extra (big : primeP ≤ d) :
    E (E d) + 1 ≤ meshDepth d := by
  have a := Price.budget (E_le_jump 0 d)
  have h := (width_cost (big.trans ((E.grows _).trans (E.grows _)))).2.2
  exact (Nat.add_le_add le_rfl (by decide : 1 ≤ 4)).trans
    (h.trans ((Price.budget a).trans (jump_order (by decide : 2 ≤ 5) _)))

def ticks (big : primeP ≤ d) (u : Exps d) : ℕ :=
  Classical.choose (clear_pos (big.trans ((jump 5).grows _))
    ((scale_short big u).mono ((Nat.le_succ _).trans (scale_extra big))) (scale_pos u))

theorem ticks_spec (big : primeP ≤ d) (u : Exps d) :
    ((ticks big u:ℕ):ℚ) = clearing (meshDepth d) * scale u ∧ 0 < ticks big u ∧
    ticks big u ≤ clearing (meshDepth d)*scalarBound (meshDepth d) :=
  Classical.choose_spec (clear_pos (big.trans ((jump 5).grows _))
    ((scale_short big u).mono ((Nat.le_succ _).trans (scale_extra big))) (scale_pos u))

theorem ticks_step (big : primeP ≤ d) (u : Exps d) (i : Ax d) (h : u i ≠ 5) :
    (ticks big (inc i u) : ℚ)*i.val = (ticks big u:ℚ) := by
  rw [(ticks_spec big _).1,(ticks_spec big _).1,mul_assoc,scale_step u i h]

theorem hits (big : primeP ≤ d) (u : Exps d) (ha : Short d a) :
    ∃ j : ℤ, (j:ℚ) = ticks big u * a := by
  rw [(ticks_spec big _).1,mul_assoc]
  have e := (E.grows d).trans (E.grows _)
  exact clear_rat (big.trans ((jump 5).grows _))
    (((scale_short big u).mul (ha.mono e)).mono (scale_extra big))

#print axioms ticks_step
end ConcreteF.Windows.Arch.Dom

