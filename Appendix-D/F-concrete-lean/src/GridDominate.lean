import GridCost

/-! A union of arbitrary bad choices is bounded by the three common discrepancy averages. -/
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

structure Request (d L M : ℕ) where
  k : ℚ
  b : Pair
  pos : 0 < k
  upper : k ≤ M
  lower : 1 ≤ (M:ℚ)*k
  coeff : Short d k
  small : Fits (4*radius L) b
  first : Short d b.1
  second : Short d b.2

def Request.map (q : Request d L M) := shiftBy q.k q.b

theorem Request.bound (q : Request d L M) (big : primeP ≤ d) (hl : 0 < L)
    {f : Pair → ℝ} (nn : ∀ z, 0 ≤ f z) (one : ∀ z, f z ≤ 1) :
    left big L (f ∘ q.map) ≤ factor M * right big L M f + 1/6 :=
  shift_bound big hl ⟨q.k,mem_slopes.mpr ⟨q.coeff,q.pos⟩⟩ q.upper q.lower q.b
    q.small q.first q.second nn one

def Light (d : ℕ) (z : Pair) := Short d z.1 ∧ Short d z.2

theorem inner_short (big : primeP ≤ d) (hl : L ≤ d)
    (u : Exps d) {z : Pair} (hz : z ∈ inner (ticks big u) L) : Light (gridCap d) z := by
  have a := (ticks_spec big u).2.1
  have b : inner (ticks big u) L ⊆ outer 0 (ticks big u) L := by
    apply Finset.image_mono
    have sub : ints (ticks big u) ⊆ ints ((0+4)*ticks big u) := by
      intro i hi
      rw [ints,Finset.mem_Icc] at hi ⊢
      omega
    exact Finset.product_subset_product sub sub
  exact outer_short big (Nat.zero_le _) hl u (b hz)

theorem three (big : primeP ≤ d) (hl : 0 < L) (ld : L ≤ d)
    (q : Fin 3 → Request d L M) (F : Fin 3 → Pair → ℝ)
    (nn : ∀ i z, 0 ≤ F i z) (one : ∀ i z, F i z ≤ 1)
    (fail : ∀ z, Light (gridCap d) z → Fits (radius L) z →
      ∃ i, F i ((q i).map z) = 1) :
    1 ≤ 2 * factor M * ∑ i, right big L M (F i) := by
  have high : 1 ≤ left big L (fun z => ∑ i, F i ((q i).map z)) := by
    refine Finset.le_expect Finset.univ_nonempty ?_
    intro u _
    have hn := (ticks_spec big u).2.1
    refine Finset.le_expect (inner_ne hn hl) ?_
    intro z h
    obtain ⟨i,e⟩ := fail z (inner_short big ld u h) (inner_size hn hl h)
    exact e.ge.trans (Finset.single_le_sum (f:=fun i => F i ((q i).map z)) (fun j _ => nn _ _)
      (Finset.mem_univ _))
  have price := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (q i).bound big hl (nn i) (one i))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at price
  have eq : left big L (fun z => ∑ i, F i ((q i).map z)) =
      ∑ i, left big L (F i ∘ (q i).map) := by
    simp only [left,Finset.expect_sum_comm,Function.comp_apply]
  rw [eq] at high
  linarith only [high,price]

#print axioms three
end ConcreteF.Windows.Arch.Dom

