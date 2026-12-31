import ResidualProductMesh

/-!
# Extending a refinement by inactive places

A refinement made early in the construction is used on the final
finite product of places. At each additional finite place the two
measures are the probability on the integral ring, and the multiplier
must be 1. An additive change of variables on this coordinate supplies
the local refinement with zero loss. All active coordinates use the
usual multiplicative mesh.
-/
open MeasureTheory Set Metric
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.TriEnergy.Residual

section Local
variable {B I : Type} [NormedField B] [ProperSpace B] [MeasurableSpace B]
    [BorelSpace B] [IsUltrametricDist B]

theorem integral_refine {d : B} (hd : ‖d‖ ≤ 1)
    {s : B → I} (hs : Fibers s) {a : ℝ} (ha : 0 ≤ a) :
    LocalRefinement (ballLaw d 1 one_pos) (ballLaw 1 1 one_pos)
      (fun p => p.2 + (p.1-1)) s (fun _ => 1) a 0 0 := by
  have same : ballLaw d 1 one_pos = ballLaw 1 1 one_pos := by
    apply ballLaw_eq
    apply IsUltrametricDist.closedBall_eq_of_mem
    rw [mem_closedBall,dist_eq_norm,sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (by simpa using hd))
  rw [same]
  refine ⟨by fun_prop,hs,le_rfl,?_,?_⟩
  · filter_upwards [ballLaw_supported (1:B) one_pos] with y hy
    rw [mem_closedBall,dist_eq_norm] at hy
    have eq : (fun x => y + (x-1)) = fun x : B => x+(y-1) := by funext; abel
    rw [eq,ballLaw_shift one_pos hy]
    exact TV.refl _
  refine ⟨Set.univ,MeasurableSet.univ,by simpa using ha,?_⟩
  filter_upwards [ballLaw_supported (1:B) one_pos] with x hx
  intro _
  rw [mem_closedBall,dist_eq_norm] at hx
  rw [ballLaw_shift one_pos hx]
  simp only [sub_self,add_zero,Measure.map_id']
  exact TV.refl _
end Local

namespace BoxMesh

variable {A P : Type} {K : P → Type} [∀ i, NormedField (K i)] (M : BoxMesh A K)
    (T : M.Net) (active : Set P)

def paddedRadius (i : P) := if i ∈ active then M.E i else 1

theorem padded_pos (i : P) : 0 < M.paddedRadius active i := by
  unfold paddedRadius
  split
  · exact M.hE i
  exact one_pos

def paddedMultiplier (s : M.Index T) : (A → ℂ) × (∀ i, K i) :=
  ((M.multiplier T s).1,fun i => if i ∈ active then (M.multiplier T s).2 i else 1)

theorem padded_nonzero (s : M.Index T) :
    (∀ i, (M.paddedMultiplier T active s).1 i ≠ 0) ∧
    (∀ i, (M.paddedMultiplier T active s).2 i ≠ 0) := by
  refine ⟨(M.nonzero T s).1,?_⟩
  intro i
  by_cases h : i ∈ active
  · simpa only [paddedMultiplier,if_pos h] using (M.nonzero T s).2 i
  simp [paddedMultiplier,h]

def paddedAction (i : P) (p : K i × K i) : K i :=
  if i ∈ active then p.1*p.2 else p.2 + (p.1-1)

def paddedRep (i : P) (s : ↥(ballGrid (T.val i) (M.V i) (M.threshold i))) :=
  if i ∈ active then s.val else 1

variable [Fintype A] [Fintype P] [∀ i, ProperSpace (K i)] [∀ i, MeasurableSpace (K i)]
    [∀ i, BorelSpace (K i)] [∀ i, IsUltrametricDist (K i)]

abbrev padded := boxLaw (K := K) (fun _ => 1) M.e (fun _ => 1)
  (M.paddedRadius active) (M.padded_pos active)

omit [∀ i, IsUltrametricDist (K i)] in
theorem padded_probability : IsProbabilityMeasure (M.padded active) :=
  boxLaw_probability _ _ _ _ _ M.he

variable {c : A → ℂ} {R : A → ℝ} {d : ∀ i, K i} {S : P → ℝ} {ε : ℝ}

omit [Fintype A] [Fintype P] in
theorem padded_fin (hS : ∀ i, 0 < S i) (h : M.Admits c R d S)
    (off : ∀ i, i ∉ active → ‖d i‖ ≤ 1 ∧ S i = 1) (i : P) :
    LocalRefinement (ballLaw (d i) (S i) (hS i))
      (ballLaw 1 (M.paddedRadius active i) (M.padded_pos active i))
      (paddedAction active i)
      (projectBall (T.val i) (M.V i) (M.threshold i) (M.E i)) (M.paddedRep T active i)
      (if i ∈ active then M.a else 0) 0 0 := by
  unfold paddedRep paddedAction
  by_cases hact : i ∈ active
  · simpa only [threshold,paddedRadius,if_pos hact] using
      ballLaw_refinement (hS i) (M.hE i) (M.hE' i) (h.motion i)
        (h.bound i) (M.hu i) (h.small i) (M.hg i) (M.cont i) M.count (T.property i)
  obtain ⟨small,eq⟩ := off i hact
  simpa only [eq,paddedRadius,if_neg hact] using
    integral_refine small (projectBall_fibers (T.val i) (M.V i) (M.threshold_pos i) (M.hE i))
      (le_refl (0:ℝ))

theorem padded_split {J : Type} {D : J → (A → ℂ) × (∀ i, K i) → (A → ℂ) × (∀ i, K i)}
    (hS : ∀ i, 0 < S i) (h : M.Admits c R d S)
    (off : ∀ i, i ∉ active → ‖d i‖ ≤ 1 ∧ S i = 1)
    (le : (26*Fintype.card A + 2*(Finset.univ.filter (fun i => i ∈ active)).card)*M.a ≤ ε)
    (incl : ∀ s : M.Index T, ∃ j, ∀ x, D j x = M.paddedMultiplier T active s * x) :
    Split ε D (boxLaw c R d S hS) (M.padded active) := by
  have pr : ∀ i, IsProbabilityMeasure (discLaw (c i) (R i)) :=
    fun i => discLaw_probability _ ((M.hm i).trans_le (h.radius i))
  have pe : ∀ i, IsProbabilityMeasure (discLaw 1 (M.e i)) :=
    fun i => discLaw_probability _ (M.he i)
  have u := LocalRefinement.pi (fun (_ : A) (p : ℂ × ℂ) => p.1*p.2)
    (fun i => projectDisc M.a (M.e i) (M.b i) (M.U i)) (fun _ => Subtype.val)
    (fun i => discLaw_refinement M.ha M.ha' (h.center i) (M.hm i)
      (h.radius i) (h.size i) (M.he i) (M.he' i) (M.hb i) (M.hb' i))
  have v := LocalRefinement.pi (paddedAction active)
    (fun i => projectBall (T.val i) (M.V i) (M.threshold i) (M.E i))
    (M.paddedRep T active) (M.padded_fin T active hS h off)
  apply (u.product v).split
  · refine le_trans (le_of_eq ?_) le
    simp only [← Finset.sum_filter,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  intro s
  obtain ⟨j,hj⟩ := incl s
  refine ⟨j,fun x => ?_⟩
  rw [hj]
  apply Prod.ext
  · rfl
  funext i
  by_cases hi : i ∈ active <;>
    simp [both,paddedMultiplier,paddedAction,paddedRep,multiplier,hi]

#print axioms integral_refine
#print axioms padded_split
end BoxMesh
end ConcreteF.TriEnergy.Residual
