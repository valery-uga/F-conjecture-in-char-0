import CRTLatticeDepth

/-! # The finite support of bounded sampled functions -/
open scoped Classical NumberField
open NumberField ExplicitCurve
noncomputable section
namespace ConcreteF.CRT.Lattice
attribute [local irreducible] ConcreteF.dimD

theorem map_short {P : Finset Place} {N t : ℕ} {x : Ground}
    (ht : primeP ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (hn : 0 < N) (n : N ≤ t) (away : IntegralAway P x)
    (hz : Bounded P t (map P N x)) : RatFunc.C x ∈ opSet omegaK (E t) := by
  have h : Label P 1 N (map P N x) x := by
    refine ⟨away,?_⟩
    rw [sub_self]
    constructor
    · intro i
      change (0:ℝ) ≤ 0 ∧ (0:ℝ) < (1:ℕ) / (N:ℝ)
      exact ⟨le_rfl,by positivity⟩
    · intro v
      change valAt v.val 0 ≤ valAt v.val ↑(1:ℕ)
      rw [map_zero,Nat.cast_one,map_one]
      exact zero_le_one
  have p := primeP_prime.one_lt.le.trans ht
  exact opSet_mono _ (cellDepth_le_E ht) (label_short p cap hn p n h hz)

theorem map_finite {P : Finset Place} {N t : ℕ}
    (ht : primeP ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (hn : 0 < N) (n : N ≤ t) :
    {x : Ground | IntegralAway P x ∧ Bounded P t (map P N x)}.Finite :=
  ((opSet omegaK (E t)).finite_toSet.preimage RatFunc.C_injective.injOn).subset
    fun _ h => map_short ht cap hn n h.1 h.2

theorem round_finite {P : Finset Place} {M N t : ℕ}
    (ht : primeP ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (hm : 0 < M) (hn : 0 < N) (m : M ≤ t) (n : N ≤ t) :
    (round P hm hn '' {z | Bounded P t z}).Finite := by
  refine ((opSet omegaK (E t)).finite_toSet.preimage RatFunc.C_injective.injOn).subset ?_
  rintro _ ⟨z,hz,rfl⟩
  exact round_short ht cap hm hn m n hz

#print axioms map_finite
#print axioms round_finite
end ConcreteF.CRT.Lattice
