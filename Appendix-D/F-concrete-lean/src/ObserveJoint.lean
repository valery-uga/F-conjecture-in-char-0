import ObserveSeries

/-! A bounded witness for the full quadratic group supplies both its
quadratic chart and the linear restriction used in the starred case. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Counts

variable {T : Table Ground} {J : Type} [Fintype J] {t x j0 : ℕ}
variable {I : Type} [Fintype I]

theorem select (big : primeP ≤ t) (le : E t ≤ x) (count : Fintype.card I ≤ 10)
    (C : I → J → Chart T) (d : I → J → ℝ)
    (nn : ∀ i j, 0 ≤ d i j)
    (norm : ∀ i, ∑ j, sqNorm T (C i j).f ≤ 1)
    (drift : ∀ i, ∑ j, d i j ^ 2 ≤ 4*(error t/100)^2)
    (ok : ∀ i j, (C i j).allowed (schedule j0 big le) (d i j)) :
    ∃ n, Nonempty (∀ i, Profiles (C i) (schedule j0 big le) n (error t)) ∧ n < steps t := by
  let D : I × J → Chart T := fun p => C p.1 p.2
  let b : I × J → ℝ := fun p => d p.1 p.2
  have high : (Fintype.card I:ℝ) ≤ 10 := by exact_mod_cast count
  have by_norm : ∑ p, sqNorm T (D p).f ≤ 10 := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum (fun i _ => norm i)).trans ?_
    simpa using high
  have by_drift : ∑ p, b p ^ 2 ≤ (error t/2)^2 := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum (fun i _ => drift i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ 4*(error t/100)^2)).trans ?_
    nlinarith [sq_nonneg (error t)]
  obtain ⟨n,⟨p⟩⟩ := profiles D (s:=schedule j0 big le) (order big).2.2 by_norm (steps_price big)
    (b:=b) (fun p => nn p.1 p.2) by_drift (fun p => ok p.1 p.2)
  exact ⟨n,⟨fun i => p.restrict ⟨fun j => (i,j),fun _ _ e => (Prod.mk.inj e).2⟩⟩,p.lt⟩

#print axioms select
end ConcreteF.Windows.Observe
