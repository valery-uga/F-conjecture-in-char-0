import VecClipCarryGround
import VecClipConsistentPlaces
import SignedCutSelect

/-!
# Positive transfer with the same list conventions as signed selection

The signed construction produces a positive family. Passing that family
through a further average uses the same explicit arithmetic, normalizer,
and translation lists. Only the vectors at the cuts change.
-/
open scoped Classical
open ConcreteF.Final ExplicitCurve
noncomputable section
namespace ConcreteF.TriEnergy.Positive
open Signed

section OverGround
variable {T : Table Ground} {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {S : Places} {g : T.Point → ℝ} {f : ↥S → T.Point → ℝ} {L : Layers}
  {x : ℕ} {t τ δ η η₀ : ℝ} {F : T.Active → Prop}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5500 in
theorem selected_ground
    (h : Adequate L S x t (workError τ δ η₀ η)) (scale : Scales act D)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η₀) (hη : 0 < η)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK x)
    (hn : Tree.levels (cutError τ δ η₀/2) ≤ x)
    (ex : TranslationExclusion T F (Z.image act) (compareMass τ δ) η₀)
    (inp : Family T f (Signed.singles D L.ambient S t (selectionDepth x))
      (workPrecision τ δ η₀ η))
    (hg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (L.support act 0) (2*workError τ δ η₀ η)) :
    ∃ j < L.steps, ∃ q : ↥(L.products act j) → ℝ, IsLaw q ∧
      Result T F (radial T f (fullCut ↥S)) g (fun i => avgShift T q Subtype.val (f i))
        (singleTests act D L S t (splitDepth x) (selectionDepth x) j) τ (level τ δ) δ η := by
  have hu : 0 < cutError τ δ η₀ :=
    separationError_pos (level_bounds ht ht1 hd hd1).1 (by positivity) he
  obtain ⟨rt,pos,one,_,sm,_⟩ := cut_rates ht ht1 hd hd1 hu hη
  have base : ((2*L.denom 0:ℕ):ℝ)⁻¹ ≤ t := by
    apply le_trans _ h.precision
    exact inv_anti₀ (Nat.cast_pos.mpr L.width) (Nat.cast_le.mpr (by
      simp [Layers.denom]; omega))
  exact carry_ground T (y := x) (x := splitDepth x) scale ht ht1 hd hd1 he
    rt pos one sm h.enough h.count h.sub h.large le_rfl le_rfl h.price h.width base hn
    h.cap hz F ex inp hg ng bg dg

end OverGround

section Assignment
variable {k I : Type*} [Field k] [Fintype I] (T : Table k)
  {X Y Z : I → Finset (Posn k)} {P : Cut I → Finset (Posn k)}
  {f y : I → T.Point → ℝ} {g : T.Point → ℝ}
  {τ σ δ ρ η ξ u : ℝ} {F : T.Active → Prop}

theorem Family.relax (a : Family T f X ξ) (hn : 0 ≤ ξ) (hu : ξ ≤ u)
    (inc : ∀ i, Y i ⊆ X i) : Family T f Y u := by
  obtain ⟨r,hr,mv⟩ := a.motion
  exact ⟨a.finite,a.pos,a.size,r,hr.trans (pow_le_pow_left₀ hn hu 2),
    fun i p hp => mv i p (inc i hp)⟩

/-- If the old assignment is known, coverage in a different output
component is charged as a conflict. Only the original parts W i need
be disjoint. -/
theorem aligned (out : Result T F (radial T f (fullCut I)) g y Y τ σ δ η)
    (sm : σ ≤ τ)
    (bad : mass T.wt (conflict T F f y σ) ≤ ρ)
    (W : I → T.Active → Prop) (disj : ∀ p i j, W i p → W j p → i = j)
    (cover : ∀ p i, W i p → F p ∧ τ ≤ atCore T (f i) p ∧ τ ≤ atCore T g p) :
    ∑ i, mass T.wt (fun p => W i p ∧ atCore T (y i) p < σ) < δ + ρ := by
  let L := fun p => F p ∧ (∃ j, τ ≤ atCore T (f j) p) ∧ τ ≤ atCore T g p ∧
      ¬∃ j, σ ≤ atCore T (y j) p
  have lost : mass T.wt L < δ := carry_any T out
  have both := (mass_union_le T.wt_nn L (conflict T F f y σ)).trans_lt (add_lt_add_of_lt_of_le lost bad)
  refine lt_of_le_of_lt ?_ both
  unfold mass
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h : ∃ i, W i p
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · apply mul_le_mul_of_nonneg_left _ (T.wt_nn _)
      apply flag_mono
      rintro ⟨_,low⟩
      obtain ⟨e,a,b⟩ := cover p i hi
      by_cases q : ∃ j, σ ≤ atCore T (y j) p
      · obtain ⟨j,hj⟩ := q
        exact Or.inr ⟨e,i,j,fun eq => low.not_ge (eq.symm ▸ hj),sm.trans a,hj⟩
      · exact Or.inl ⟨e,⟨i,a⟩,b,q⟩
    · intro j _ ne
      rw [flag_false (fun h => ne (disj p j i h.1 hi)),mul_zero]
  · rw [Finset.sum_eq_zero (fun i _ => by
      rw [flag_false (fun a => h ⟨i,a.1⟩),mul_zero])]
    exact mul_nonneg (T.wt_nn p) (flag_nn _)

theorem aligned_by_test (out : Result T F (radial T f (fullCut I)) g y Y τ σ δ η)
    (sm : σ ≤ τ) (inp : Family T f X ξ)
    (hξ : 0 ≤ ξ) (hη : 0 ≤ η) (inerr : ξ ≤ u) (outerr : η ≤ u)
    (left : ∀ C i, C i = true → P C ⊆ X i) (right : ∀ C i, C i = true → P C ⊆ Y i)
    (sep : ∀ C, DisjointTest T F (P C) (P (complementCut C)) σ (ρ/4) u)
    (W : I → T.Active → Prop) (disj : ∀ p i j, W i p → W j p → i = j)
    (cover : ∀ p i, W i p → F p ∧ τ ≤ atCore T (f i) p ∧ τ ≤ atCore T g p) :
    ∑ i, mass T.wt (fun p => W i p ∧ atCore T (y i) p < σ) < δ + ρ :=
  aligned T out sm (consistent T (hξ.trans inerr)
    (Family.relax T inp hξ inerr (fun _ => Finset.Subset.refl _))
    (Family.relax T (family_of_signed T out) hη outerr (fun _ => Finset.Subset.refl _))
    left right sep) W disj cover

end Assignment
#print axioms selected_ground
#print axioms aligned_by_test
end ConcreteF.TriEnergy.Positive
