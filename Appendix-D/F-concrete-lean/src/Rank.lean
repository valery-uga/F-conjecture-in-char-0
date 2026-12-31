import MainTheorem

/-!
# Rooted four-partition columns, without repetitions

For a set of finite labels A, a row is a retained subset of size at least
three. The columns have integral 0-1 entries. Numeric labels on the three
nonroot parts are auxiliary, so we index the columns by the image of all
named partitions. Below we check that this identifies exactly the namings
of the same underlying partition. Finally we prove full row rank by
triangular elimination, directly in these coordinates.
-/
open RationalSections.LabelHeight
open scoped Classical
noncomputable section
namespace ConcreteF

variable {A : Type*}

/-- The integral entries of the pullback cotangent tests against an F-curve. -/
def fColumn (c : RootedPartition A) (S : PsiIndex A) : ℤ :=
  if (fun i => c.val (some i)) '' (S.val : Set A) = ({1, 2, 3} : Set (Fin 4)) then 1 else 0

@[simp] theorem fColumn_one_iff (c : RootedPartition A) (S : PsiIndex A) :
    fColumn c S = 1 ↔
    (fun i => c.val (some i)) '' (S.val : Set A) = ({1, 2, 3} : Set (Fin 4)) := by
  simp [fColumn]

theorem fColumn_real (c : RootedPartition A) (S : PsiIndex A) :
    (fColumn c S : ℝ) =
      if (fun i => c.val (some i)) '' (S.val : Set A) = ({1,2,3} : Set (Fin 4)) then 1 else 0 := by
  simp [fColumn, apply_ite]

theorem fColumn_nonzero (c : RootedPartition A) (S : PsiIndex A) (i : A)
    (hi : i ∈ S.val) (h : fColumn c S ≠ 0) : c.val (some i) ≠ 0 := by
  have eq : fColumn c S = 1 := by unfold fColumn at *; split at h <;> simp_all
  intro e
  have : 0 ∈ ({1,2,3} : Set (Fin 4)) := by
    rw [← (fColumn_one_iff c S).mp eq]
    exact ⟨i, hi, e⟩
  exact (by decide : (0 : Fin 4) ∉ ({1,2,3} : Set (Fin 4))) this

/-- Choose one column supported on subsets of S with value 1 at S. -/
theorem fColumn_triangular (S : PsiIndex A) :
    ∃ c : RootedPartition A, fColumn c S = 1 ∧
      ∀ R : PsiIndex A, fColumn c R ≠ 0 → R.val ⊆ S.val := by
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp S.property
  let a : A → Fin 4 := fun t =>
    if t ∈ S.val then if t = i then 1 else if t = j then 2 else 3 else 0
  have ai : a i = 1 := by simp [a, hi]
  have aj : a j = 2 := by simp [a, hj, hij.symm]
  have ak : a k = 3 := by simp [a, hk, hik.symm, hjk.symm]
  let c : RootedPartition A := ⟨fun t => Option.elim t 0 a, rfl, by
    intro r
    fin_cases r
    · exact ⟨none, rfl⟩
    · exact ⟨some i, ai⟩
    · exact ⟨some j, aj⟩
    · exact ⟨some k, ak⟩⟩
  refine ⟨c, (fColumn_one_iff c S).mpr ?_, ?_⟩
  · change a '' (S.val : Set A) = _
    apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      have h : t ∈ S.val := ht
      simp only [a, if_pos h]
      split_ifs <;> decide
    · intro b hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl|rfl|rfl
      · exact ⟨i, hi, ai⟩
      · exact ⟨j, hj, aj⟩
      · exact ⟨k, hk, ak⟩
  · intro R hR t ht
    by_contra hn
    exact fColumn_nonzero c R t ht hR (show a t = 0 by simp [a, hn])

variable (A) [Fintype A]

/-- Each distinct column occurs exactly once. -/
def fCols : Finset (PsiIndex A → ℤ) := Finset.univ.image (fColumn (A := A))

def asCol (c : RootedPartition A) : ↥(fCols A) :=
  ⟨fColumn c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩

/-- Full row rank in the form required for the signed minor formula.
The only column entries besides the pivot that can contribute are
indexed by strictly smaller retained subsets. -/
theorem fCols_rank (x : PsiIndex A → ℝ)
    (hx : ∀ c : ↥(fCols A), ∑ R, x R * (c.val R : ℝ) = 0) : x = 0 := by
  have vanish (s : Finset A) : ∀ hs : 3 ≤ s.card, x ⟨s, hs⟩ = 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro hs
      let S : PsiIndex A := ⟨s, hs⟩
      obtain ⟨c, one, tri⟩ := fColumn_triangular S
      have e : ∑ R, x R * (fColumn c R : ℝ) = 0 := hx (asCol A c)
      rw [Finset.sum_eq_single S, one, Int.cast_one, mul_one] at e
      · exact e
      · intro R _ ne
        by_cases h : fColumn c R = 0
        · rw [h, Int.cast_zero, mul_zero]
        have ss : R.val ⊂ s := Finset.ssubset_iff_subset_ne.mpr
          ⟨tri R h, fun he => ne (Subtype.ext he)⟩
        have eq : x R = 0 := ih _ ss R.property
        rw [eq, zero_mul]
      · exact fun no => False.elim (no (Finset.mem_univ _))
  exact funext fun S => vanish S.val S.property

#print axioms fCols_rank
end ConcreteF
