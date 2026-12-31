import VecClipConsistency

/-!
# Single-place motion lists control all conflicting assignments

After fixing the initial translation exclusion, the same finite scalar
depth works for the singletons and for every cut. This application can be
used with two copies of a single family.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (AllPlaces PrimeOf placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Positive

variable (act : Ground → Posn Ground)
    {S : Finset (AllPlaces Ground)} {b d t x : ℕ} {τ δ η : ℝ}

def singles (S : Finset (AllPlaces Ground)) (d b : ℕ) (v : ↥S) :=
  placeShifts act {v.val} d b

theorem cuts_subset (A : Cut ↥S) (i : ↥S) (hi : A i = true) :
    placeShifts act (Signed.restrictPlaces A) d b ⊆ singles act S d b i := by
  have pick : i.val ∈ Signed.restrictPlaces A :=
    (Signed.restrictPlaces_mem A _).mpr ⟨i.property,hi⟩
  intro g hg
  obtain ⟨y,hy,small,rfl⟩ := (placeShifts_mem _ _).mp hg
  refine (placeShifts_mem _ _).mpr ⟨y,hy,?_,rfl⟩
  intro v hv
  rw [Finset.mem_singleton.mp hv]
  exact small _ pick

set_option maxHeartbeats 600000 in
theorem consistent_ground (S : Finset (AllPlaces Ground))
    (zero : act 0 = 1) (add : ∀ a b, act (a+b) = act a * act b)
    (ht : primeP ≤ t) (tx : t ≤ x) (hb : 0 < b) (bx : b ≤ x)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ P x)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK t)
    (htau : 0 < τ) (htau1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η)
    (hn : Tree.levels (separationError τ (δ/4) η / 2) ≤ x)
    (B : Table Ground) (F : B.Active → Prop)
    (ex : TranslationExclusion B F (Z.image act) ((δ/4/4)*(separationLevel τ (δ/4))^2) η)
    {f g : ↥S → B.Point → ℝ}
    (hf : Family B f (singles act S (E (E x)) b) (separationError τ (δ/4) η))
    (hg : Family B g (singles act S (E (E x)) b) (separationError τ (δ/4) η)) :
    mass B.wt (conflict B F f g τ) ≤ δ := by
  have p : 0 < δ/4 := by positivity
  have u := (separationError_pos htau p he).le
  refine consistent B u hf hg (cuts_subset act) (cuts_subset act) ?_
  intro A
  apply disjoint_ground act _ _ zero add (Signed.restrictPlaces_disjoint A) ht tx hb bx _
    hz htau htau1 p (by linarith) he hn B F ex
  rw [Signed.restrictPlaces_union]
  exact cap

section Charge
variable {k J : Type*} [Field k] [Fintype J]
    {B : Table k} {f g : J → B.Point → ℝ} {F : B.Active → Prop}

/-- One family of pieces must be disjoint. The tests on the second
family can record every conflicting index simultaneously. -/
theorem conflict_charges (bound : mass B.wt (conflict B F f g τ) ≤ δ)
    (W : J → B.Active → Prop)
    (disj : ∀ p i j, W i p → W j p → i = j)
    (covered : ∀ p i, W i p → F p ∧ τ ≤ f i (row B B.core p)) :
    ∑ i, mass B.wt (fun p => W i p ∧ ∃ j, i ≠ j ∧ τ ≤ g j (row B B.core p)) ≤ δ := by
  apply le_trans _ bound
  unfold mass
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h : ∃ i, W i p
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · apply mul_le_mul_of_nonneg_left _ (B.wt_nn _)
      obtain ⟨hp,a⟩ := covered p i hi
      apply flag_mono
      rintro ⟨_,j,ne,b⟩
      exact ⟨hp,i,j,ne,a,b⟩
    · intro j _ ne
      rw [flag_false (fun h => ne (disj p j i h.1 hi)),mul_zero]
  · rw [Finset.sum_eq_zero (fun i _ => by
      rw [flag_false (fun a => h ⟨i,a.1⟩),mul_zero])]
    exact mul_nonneg (B.wt_nn p) (flag_nn _)

end Charge
#print axioms consistent_ground
#print axioms conflict_charges
end ConcreteF.TriEnergy.Positive
