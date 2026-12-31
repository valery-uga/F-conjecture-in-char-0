import VecClipCuts
import VecClipFamily

/-!
# Positive families on cuts

The pointwise Euclidean length of a subfamily dominates each selected
component. Its squared norm and motion admit bounds by the respective
sums of squares. No size of the set of places enters these inequalities.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Positive

variable {k S : Type*} [Field k] [Fintype S] (T : Table k)
  {f g : S → T.Point → ℝ} {C : Cut S} {τ u : ℝ}

def sites (C : Cut S) := Finset.univ.filter (fun j => C j = true)

@[simp] theorem mem_sites {j : S} : j ∈ sites C ↔ C j = true := by simp [sites]

def fullCut (S : Type*) : Cut S := fun _ => true

@[simp] theorem sites_full : sites (fullCut S) = Finset.univ := by simp [sites,fullCut]

def radial (f : S → T.Point → ℝ) (C : Cut S) (p : T.Point) :=
  Real.sqrt (∑ j ∈ sites C, (f j p)^2)

theorem radial_nn (f : S → T.Point → ℝ) (C : Cut S) :
    0 ≤ radial T f C := fun _ => Real.sqrt_nonneg _

theorem radial_sq (f : S → T.Point → ℝ) (C : Cut S) (p : T.Point) :
    radial T f C p ^2 = ∑ j ∈ sites C, (f j p)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem radial_le_all (f : S → T.Point → ℝ) (C : Cut S) :
    radial T f C ≤ radial T f (fullCut S) := by
  intro p
  unfold radial
  rw [sites_full]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))

theorem le_radial {i : S} (hi : C i = true) (f : S → T.Point → ℝ) :
    f i ≤ radial T f C := by
  intro p
  exact Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun j => (f j p)^2) (fun _ _ => sq_nonneg _) (mem_sites.mpr hi))

theorem radial_finite (hf : ∀ j, FiniteVec T (f j)) (C : Cut S) :
    FiniteVec T (radial T f C) := by
  apply (Set.finite_iUnion (fun j => (hf j).finite)).subset
  intro i hi
  by_contra h
  have eq (j : S) : f j i = 0 := by
    by_contra t
    exact h (Set.mem_iUnion.mpr ⟨j,t⟩)
  apply hi
  simp [radial,eq]

theorem radial_sum (hf : ∀ j, FiniteVec T (f j)) (C : Cut S) :
    sqNorm T (radial T f C) = ∑ j ∈ sites C, sqNorm T (f j) := by
  simp only [sqNorm,radial_sq,Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun j _ => (hf j).sq_summable)

theorem radial_norm (hf : ∀ j, FiniteVec T (f j))
    (size : ∑ j, sqNorm T (f j) ≤ 1) (C : Cut S) :
    rootNorm T (radial T f C) ≤ 1 := by
  have eq := radial_sum T hf C
  apply Real.sqrt_le_iff.mpr
  rw [one_pow,eq]
  exact ⟨zero_le_one,(Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sqNorm_nn _ _)).trans size⟩

theorem radial_lip (f g : S → T.Point → ℝ) (C : Cut S) (p : T.Point) :
    |radial T f C p - radial T g C p| ≤ radial T (f-g) C p := by
  have q : ∑ j ∈ sites C, f j p * g j p ≤ radial T f C p * radial T g C p :=
    Real.sum_mul_le_sqrt_mul_sqrt (sites C) (fun j => f j p) (fun j => g j p)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,sub_sq,radial_sq,radial_sq]
  simp only [Pi.sub_apply,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum]
  linarith only [q]

theorem radial_shift (f : S → T.Point → ℝ) (C : Cut S) (a : Posn k) :
    shift T a (radial T f C) = radial T (fun j => shift T a (f j)) C := rfl

theorem radial_drift (hf : ∀ j, FiniteVec T (f j))
    (C : Cut S) (a : Posn k) :
    sqNorm T (shift T a (radial T f C)-radial T f C) ≤
      ∑ j ∈ sites C, sqNorm T (shift T a (f j)-f j) := by
  let v := fun j => shift T a (f j)
  have hv (j) : FiniteVec T ((v-f) j) := ((hf j).shift a).sub (hf j)
  rw [radial_shift]
  refine le_trans ?_ (radial_sum T hv C).le
  refine sqNorm_mono T ((radial_finite T (fun j => (hf j).shift a) C).sub (radial_finite T hf C))
    (radial_finite T hv C) ?_
  exact fun i => (radial_lip T v f C i).trans (le_abs_self _)

/-- The input drift can be the sum of per-component maxima. -/
theorem radial_moves (hf : ∀ j, FiniteVec T (f j))
    (hu : 0 ≤ u) {r : S → ℝ} (hr : ∑ i, (r i)^2 ≤ u^2)
    (C : Cut S) (P : Finset (Posn k))
    (h : ∀ i, C i = true → Signed.Moves T (f i) P (r i)) :
    Signed.Moves T (radial T f C) P u := by
  intro a ha
  refine Real.sqrt_le_iff.mpr ⟨hu,(radial_drift T hf C a).trans ?_⟩
  have inc : ∑ i ∈ sites C, (r i)^2 ≤ ∑ i, (r i)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ (inc.trans hr)
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← rootNorm_sq]
  exact pow_le_pow_left₀ (rootNorm_nn T _) (h i (mem_sites.mp hi) a ha) _

#print axioms radial_norm
#print axioms radial_moves
end ConcreteF.TriEnergy.Positive
