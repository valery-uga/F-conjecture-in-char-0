import GridClear

/-! A uniform square grid with a known size and an explicit denominator. -/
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


abbrev Pair := ℚ × ℚ

def ints (m : ℕ) := Finset.Icc (-(m:ℤ)) (m:ℤ)

def square (m n : ℕ) := (ints m ×ˢ ints m).image fun p =>
  ((p.1:ℚ)/n,(p.2:ℚ)/n)

theorem card_ints (m : ℕ) : (ints m).card = 2*m+1 := by
  rw [ints,Int.card_Icc]
  omega

theorem card_square (hn : 0 < n) (m) : (square m n).card = (2*m+1)^2 := by
  have nz : (n:ℚ) ≠ 0 := by positivity
  rw [square,Finset.card_image_of_injective,Finset.card_product,card_ints,sq]
  intro x y h
  have a := (div_left_inj' nz).mp (congrArg Prod.fst h)
  have b := (div_left_inj' nz).mp (congrArg Prod.snd h)
  exact Prod.ext (Int.cast_injective a) (Int.cast_injective b)

theorem int_mem {m : ℕ} : i ∈ ints m ↔ |(i:ℚ)| ≤ m := by
  rw [ints,Finset.mem_Icc,abs_le]
  norm_cast

theorem int_small {m : ℕ} (h : i ∈ ints m) : i.natAbs ≤ m := by
  rw [ints,Finset.mem_Icc] at h
  omega

def onGrid (m n : ℕ) (a : ℚ) := |a| ≤ (m:ℚ)/n ∧ ∃ i : ℤ, (i:ℚ) = n*a

theorem int_rep {m : ℕ} (hn : 0 < n) : onGrid m n a ↔ ∃ i ∈ ints m, (i:ℚ)/n = a := by
  have pn : (0:ℚ) < n := by positivity
  constructor
  · rintro ⟨le,i,eq⟩
    refine ⟨i,int_mem.mpr ?_,by rw [eq,mul_div_cancel_left₀ _ pn.ne']⟩
    rw [eq,abs_mul,abs_of_pos pn,mul_comm]
    exact (le_div_iff₀ pn).mp le
  rintro ⟨i,hi,rfl⟩
  refine ⟨?_,i,by rw [mul_div_cancel₀ _ pn.ne']⟩
  rw [abs_div,abs_of_pos pn]
  exact div_le_div_of_nonneg_right (int_mem.mp hi) pn.le

theorem mem_square {m : ℕ} (hn : 0 < n) {q : Pair} :
    q ∈ square m n ↔ onGrid m n q.1 ∧ onGrid m n q.2 := by
  rw [int_rep hn,int_rep hn]
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,mem,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp mem
    exact ⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩
  rintro ⟨⟨i,hi,e⟩,⟨j,hj,f⟩⟩
  exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,Prod.ext e f⟩

theorem grid_short {m : ℕ} {q : Pair} (h : q ∈ square m n)
    (a : m ≤ d) (b : n ≤ d) : Short (d+2) q.1 ∧ Short (d+2) q.2 := by
  obtain ⟨⟨i,j⟩,mem,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp mem
  have s := Short.nat (b.trans (Nat.le_succ _))
  exact ⟨(short_int ((int_small hi).trans a)).div s,(short_int ((int_small hj).trans a)).div s⟩

#print axioms mem_square
end ConcreteF.Windows.Arch.Dom

