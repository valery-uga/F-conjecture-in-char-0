import ObserveProfile

/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy
variable {N : ℕ}
variable {T : Table Ground} {g : Posn Ground} {f : T.Point → ℝ} {δ : ℝ}
variable {J : Type} [Fintype J] {e : ℝ} {s : Schedule N}

structure Profiles (C : J → Chart T) (s : Schedule N) (i : ℕ) (e : ℝ) where
  lt : i < N
  r : J → ℝ
  nn : ∀ j, 0 ≤ r j
  sum : ∑ j, r j ^ 2 ≤ e^2
  p : ∀ j, (C j).Profile s i (r j)

theorem profiles (C : J → Chart T) (hn : 0 < N)
    (norm : ∑ j, sqNorm T (C j).f ≤ 10) (size : 120 ≤ (N:ℝ)*(e/2)^2)
    {b : J → ℝ} (nn : ∀ j, 0 ≤ b j) (cost : ∑ j, b j ^ 2 ≤ (e/2)^2)
    (ok : ∀ j, (C j).allowed s (b j)) :
    ∃ i, Nonempty (Profiles C s i e) := by
  have bound : ∑ j, familySq T (fun _ => 1) (C j).tuple ≤ (N:ℝ)*(e/2)^2 := by
    refine (Finset.sum_le_sum fun j _ => (C j).tuple_size).trans ?_
    rw [←Finset.mul_sum]
    linarith only [norm,size]
  obtain ⟨i,hi,p,r,nr,sr,dr⟩ := s.ladder.common (fun j => (C j).g)
    (fun j => (C j).linear) (fun j => (C j).v) (fun j => (C j).tuple)
    (fun j _ => (C j).finite.mul_right _) hn bound
  have total : ∑ j, (b j+r j)^2 ≤ e^2 := by
    have h (j) : (b j+r j)^2 ≤ 2*(b j)^2 + 2*(r j)^2 := by nlinarith [sq_nonneg (b j-r j)]
    refine (Finset.sum_le_sum fun j _ => h j).trans ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    linarith only [sr,cost]
  refine ⟨i,⟨⟨hi,fun j => b j+r j,fun j => add_nonneg (nn j) (nr j),total,fun j =>
    ⟨(p j).q,(p j).law,(ok j).raise (le_add_of_nonneg_right (nr j)),?_⟩⟩⟩⟩
  intro y hy t
  exact (dr j y hy t).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (nn j)) (by norm_num))

#print axioms profiles
end ConcreteF.Windows.Observe
