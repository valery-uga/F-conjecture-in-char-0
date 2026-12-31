import ExactTestsRun

/-!
# What the earlier eventual theorem implies for the exact integer test

This separates two mathematically different questions. There is an
integer algorithm, provably terminating, which starts at the proposed
radius and increments it until the finite sign test passes. Proving
that it takes zero increments would verify the example as stated.
The termination proof alone supplies no estimate on the increments.
-/
open RationalSections RationalSections.LabelHeight RationalSections.Configuration
open AlgebraicGeometry ZeroMain
namespace ConcreteF.Comparison

/-- Existence at some larger finite radius is a consequence of the
previous numerical obstruction. Its proof uses no moduli-space data. -/
theorem eventually_success :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → checkBox primeP m = true := by
  obtain ⟨s,fail,_⟩ := Localization.numerical_obstruction primeP_prime primeP_large.le
  let b := powerBasisFor primeP_prime omegaK_primitive
  refine ⟨max 1 (packingRadius b s), fun m hm => ?_⟩
  obtain ⟨pos,bound⟩ := max_le_iff.mp hm
  exact (checkBox_iff primeP_prime primeP_large omegaK_primitive pos).mpr
    (packed_cyclotomic primeP_prime primeP_large omegaK_primitive bound
      (fail s (Finset.Subset.refl s)))

theorem termination (m : ℕ) : ∃ j : ℕ, checkBox primeP (m+j) = true := by
  obtain ⟨N,pass⟩ := eventually_success
  exact ⟨N,pass _ (Nat.le_add_left N m)⟩

/-- Computable by simple successive tests. No search is run when
compiling this declaration. -/
def increments (m : ℕ) : ℕ := Nat.find (termination m)
def reach (m : ℕ) : ℕ := m + increments m

theorem pass_at_reach (m : ℕ) : checkBox primeP (reach m) = true :=
  Nat.find_spec (termination m)

theorem stop_now (m : ℕ) : reach m = m ↔ checkBox primeP m = true := by
  constructor
  · intro eq
    exact eq ▸ pass_at_reach m
  intro yes
  have h : increments m ≤ 0 := Nat.find_min' (termination m)
    (show checkBox primeP (m+0) = true by simpa using yes)
  rw [reach,Nat.eq_zero_of_le_zero h,Nat.add_zero]

theorem stop_at_proposal : reach radius = radius ↔ ¬decomposed fixedLabels :=
  (stop_now radius).trans checkProposed_iff

theorem zero_increments : increments radius = 0 ↔ 0 < minorTotal fixedLabels := by
  rw [← checkProposed_minor, show checkProposed = checkBox primeP radius from rfl,
      ← stop_now, reach, Nat.add_eq_left]

theorem larger_box_bad (m : ℕ) (hm : 1 ≤ m) :
    ¬decomposed (powerBox omegaK dimD (reach m)) :=
  (checkBox_iff primeP_prime primeP_large omegaK_primitive
    (hm.trans (Nat.le_add_right m (increments m)))).mp (pass_at_reach m)

section
open scoped Classical
noncomputable section

variable {L : Type*} [Field L] [IsAlgClosed L] [CharZero L] {ξ : L}
    (hξ : IsPrimitiveRoot ξ (3*primeP))

def names (m : ℕ) := markEquiv primeP_prime primeP_large omegaK_primitive m

include hξ in
theorem geometry_of_pass {m : ℕ} (hm : 1 ≤ m) (ok : checkBox primeP m = true)
    (M : Space L (Mat dimD m)) (G : M.StandardFacts) :
    (∃! f : M.Curve, M.Realizes (mark ξ dimD m) f) ∧
    ∀ f : M.Curve, M.Realizes (mark ξ dimD m) f →
      IsClosedImmersion f.val ∧
      divisorConclusion (powerBox omegaK dimD m) (names m) G f
        (minorCoeffs (powerBox omegaK dimD m)) (minorTotal (powerBox omegaK dimD m)) := by
  have bad := (checkBox_iff primeP_prime primeP_large omegaK_primitive hm).mp ok
  obtain ⟨_,un,emb⟩ := box_defined primeP_prime primeP_large omegaK_primitive hξ hm M G
  refine ⟨un,fun f hf => ⟨(emb f hf).choose_spec.2,?_⟩⟩
  obtain ⟨σ,e,_⟩ := embedding_at_root (Nat.mul_pos (by decide) primeP_prime.pos) omegaK_primitive hξ
  have eq : (fun i => mapRatFunc σ.toRingHom (mark omegaK dimD m i)) = mark ξ dimD m := by
    rw [← e]
    exact funext (fun i => map_mark σ.toRingHom omegaK dimD m i)
  rw [← eq] at hf
  exact minor_geometry _ bad (names m) σ.toRingHom _
    (mark_equiv_apply primeP_prime primeP_large omegaK_primitive m) G hf

/- A comparison theorem only. The label type depends on reach radius.
It is not an assertion at the original proposed radius. -/
include hξ in
theorem after_search
    (M : Space L (Mat dimD (reach radius))) (G : M.StandardFacts) :
    (∃! f : M.Curve, M.Realizes (mark ξ dimD (reach radius)) f) ∧
    ∀ f : M.Curve, M.Realizes (mark ξ dimD (reach radius)) f →
      IsClosedImmersion f.val ∧
      divisorConclusion (powerBox omegaK dimD (reach radius)) (names (reach radius)) G f
        (minorCoeffs (powerBox omegaK dimD (reach radius)))
        (minorTotal (powerBox omegaK dimD (reach radius))) :=
  geometry_of_pass hξ (size_at_least_one.trans (Nat.le_add_right _ _))
    (pass_at_reach radius) M G

end
end
#print axioms eventually_success
#print axioms increments
#print axioms pass_at_reach
#print axioms zero_increments
#print axioms geometry_of_pass
#print axioms after_search
end ConcreteF.Comparison
