import VecBasicCommon
import SignedCutContracts

/-!
# Concentric supports for simultaneous averaging

At the next scale the width is divided by 4(m+1), with m the number
of weighted components. The depth index decreases by m+1. This pays
for every product in the convolution support, one extra translation
and every requested dilation of size at most two.
-/
open scoped Classical BigOperators
open ConcreteF.CRT ConcreteF.Motions ExplicitCurve RationalSections
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed

open Common (productSet)

variable {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}

theorem sum_depth (scale : Scales act D)
    {U : Places} {d b : ℕ} (m : ℕ) (a : Posn Ground)
    (ha : a ∈ productSet (placeShifts act U d b) m) :
    ∃ z : Ground, RatFunc.C z ∈ opSet omegaK (d+m) ∧
      window U (m*(b:ℝ)⁻¹) z ∧ act z = a := by
  induction m generalizing a with
  | zero =>
    rw [productSet,Finset.mem_singleton] at ha
    refine ⟨0,?_,?_,scale.zero.trans ha.symm⟩
    · rw [map_zero]; exact opSet_zero _ _
    intro v _
    simp
  | succ m ih =>
    obtain ⟨a,h,a',h',rfl⟩ := Finset.mem_image₂.mp ha
    obtain ⟨z,hz,low,rfl⟩ := ih a h
    obtain ⟨z',hz',low',rfl⟩ := (placeShifts_mem _ _).mp h'
    refine ⟨z+z', ?_, ?_, scale.add _ _⟩
    · rw [map_add]
      exact opSet_add hz (opSet_mono _ (Nat.le_add_right d _) hz')
    intro v hv
    apply ((placeNorm v).add_le z z').trans
    refine (add_le_add (low _ hv) (low' _ hv)).trans_eq ?_
    rw [Nat.cast_succ,add_mul,one_mul]

/-- Inputs to the finite support sequence. -/
structure Layers where
  ambient : Places
  base : ℕ
  depth : ℕ
  width : 0 < base
  components : ℕ
  steps : ℕ

namespace Layers

variable (L : Layers)

def atDepth (j : ℕ) := L.depth + (L.steps-j)*(L.components+1)
def denom (j : ℕ) := L.base * (4 * (L.components+1))^j
def support (act : Ground → Posn Ground) (j : ℕ) :=
  placeShifts act L.ambient (L.atDepth j) (L.denom j)
def products (act : Ground → Posn Ground) (j : ℕ) :=
  productSet (L.support act (j+1)) L.components
def tests (act : Ground → Posn Ground) (j : ℕ) :=
  placeShifts act L.ambient (L.atDepth (j+1) + L.components) (2*L.denom j)

theorem denom_pos (j : ℕ) : 0 < L.denom j :=
  Nat.mul_pos L.width (by positivity)

theorem denom_le {i j : ℕ} (h : i ≤ j) : L.denom i ≤ L.denom j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) h)

theorem depth_le (j : ℕ) : L.depth ≤ L.atDepth j := Nat.le_add_right _ _

theorem depth_next {j : ℕ} (h : j < L.steps) :
    L.atDepth (j+1) + L.components + 1 = L.atDepth j := by
  unfold atDepth
  rw [show L.steps-j = L.steps-(j+1)+1 by omega, add_mul, one_mul]
  omega

theorem sum_small (j : ℕ) :
    (L.components:ℝ) * (L.denom (j+1):ℝ)⁻¹ ≤ ((2*L.denom j:ℕ):ℝ)⁻¹ := by
  have h : L.denom (j+1) = L.denom j * (4*(L.components+1)) := by
    unfold denom
    rw [pow_succ, mul_assoc]
  rw [h,Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat,Nat.cast_ofNat]
  have p := Nat.cast_pos (α := ℝ) |>.mpr (L.denom_pos j)
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) L.components]

theorem one_mem (scale : Scales act D) (j : ℕ) : 1 ∈ L.support act j := by
  apply (placeShifts_mem _ _).mpr
  refine ⟨0,?_,?_,scale.zero⟩
  · rw [map_zero]; exact opSet_zero _ _
  intro v _
  rw [map_zero]
  positivity

theorem commute (scale : Scales act D) (j : ℕ)
    (a : Posn Ground) (ha : a ∈ L.support act j)
    (b : Posn Ground) (hb : b ∈ L.support act j) : Commute a b := by
  obtain ⟨x,_,_,rfl⟩ := (placeShifts_mem _ _).mp ha
  obtain ⟨y,_,_,rfl⟩ := (placeShifts_mem _ _).mp hb
  change act x * act y = act y * act x
  rw [← scale.add, ← scale.add, add_comm]

theorem products_tests (scale : Scales act D) (j : ℕ) :
    L.products act j ⊆ L.tests act j := by
  intro a ha
  obtain ⟨z,hz,win,rfl⟩ := sum_depth scale L.components a ha
  exact (placeShifts_mem _ _).mpr ⟨z,hz,fun v hv => (win v hv).trans (L.sum_small j),rfl⟩

theorem inside (scale : Scales act D) (j : ℕ) (hj : j < L.steps) :
    L.products act j ⊆ L.support act j :=
  (L.products_tests scale j).trans (add_mono _ _ (by rw [← L.depth_next hj];omega)
    (L.denom_pos j) (by omega))

theorem support_start {j : ℕ} :
    L.support act j ⊆ L.support act 0 :=
  add_mono _ _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
    (L.denom_pos 0) (L.denom_le (Nat.zero_le _))

theorem half (j : ℕ) :
    2 * ((2*L.denom j:ℕ):ℝ)⁻¹ = (L.denom j:ℝ)⁻¹ := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev]
  ring

theorem tr (scale : Scales act D) (j : ℕ) (hj : j < L.steps)
    (a : Posn Ground) (ha : a ∈ L.products act j)
    (p : Posn Ground) (hp : p ∈ L.tests act j) : p*a ∈ L.support act j := by
  obtain ⟨z,hz,win,rfl⟩ := (placeShifts_mem _ _).mp (L.products_tests scale j ha)
  obtain ⟨y,hy,wiy,rfl⟩ := (placeShifts_mem _ _).mp hp
  apply (placeShifts_mem _ _).mpr
  refine ⟨y+z,?_,?_,scale.add _ _⟩
  · rw [map_add, ← L.depth_next hj]
    exact opSet_add hy hz
  intro v hv
  refine ((placeNorm v).add_le y z).trans ((add_le_add (wiy _ hv) (win _ hv)).trans_eq ?_)
  rw [← two_mul, L.half]

theorem nm (scale : Scales act D) (j : ℕ) (hj : j < L.steps)
    (a : Posn Ground) (ha : a ∈ L.products act j)
    {B : Places} {r : ℝ} {d : ℕ} (le : d ≤ L.depth)
    (p : Posn Ground) (hp : p ∈ dTest D L.ambient B r d) : p*a*p⁻¹ ∈ L.support act j := by
  obtain ⟨z,hz,win,rfl⟩ := (placeShifts_mem _ _).mp (L.products_tests scale j ha)
  obtain ⟨y,hy,_,wiy,rfl⟩ := dTest_mem.mp hp
  rw [scale.scale,mul_inv_cancel_right]
  apply (placeShifts_mem _ _).mpr
  refine ⟨(y:Ground)*z,?_,?_,rfl⟩
  · rw [map_mul, ← L.depth_next hj]
    exact opSet_mul (opSet_mono _ ((le.trans (L.depth_le _)).trans (Nat.le_add_right _ _)) hy) hz
  intro v hv
  rw [map_mul]
  exact (mul_le_mul (wiy _ hv) (win _ hv) ((placeNorm _).nonneg _)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (L.half j)

#print axioms products_tests
#print axioms tr
#print axioms nm
end Layers
end ConcreteF.TriEnergy.Signed
