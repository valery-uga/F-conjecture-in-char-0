import Rank

/-!
The incidence matrix already determines the unordered partition.
A retained triple has entry 1 precisely when it meets the three active parts.
Testing pairs in such triples recovers equality of the active labels.
-/
open RationalSections.LabelHeight
open scoped Classical
noncomputable section
namespace ConcreteF

variable {A : Type*}

/-- Equality of unordered partitions with distinguished root.
This relation allows arbitrary permutations of the three active colors. -/
def samePartition (c d : RootedPartition A) : Prop :=
  ∀ i j, c.val i = c.val j ↔ d.val i = d.val j

private theorem colorsXYZ (x y z : Fin 4) :
    ({x,y,z} : Set (Fin 4)) = {1,2,3} ↔
      x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  rw [Set.ext_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x y z
  decide

private theorem pair_iff (c : RootedPartition A) (a b : A) :
    (∃ (z : A) (T : PsiIndex A), T.val = {a,b,z} ∧ fColumn c T = 1) ↔
    c.val (some a) ≠ 0 ∧ c.val (some b) ≠ 0 ∧ c.val (some a) ≠ c.val (some b) := by
  constructor
  · rintro ⟨z,T,hT,e⟩
    rw [fColumn_one_iff,hT,Finset.coe_insert,Finset.coe_insert,Finset.coe_singleton,
      Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton,colorsXYZ] at e
    exact ⟨e.1,e.2.1,e.2.2.2.1⟩
  · rintro ⟨ha,hb,diff⟩
    have third : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
        ∃ r : Fin 4, r ≠ 0 ∧ i ≠ r ∧ j ≠ r := by decide
    obtain ⟨r,hr,ar,br⟩ := third _ _ ha hb diff
    obtain ⟨z,hz⟩ := partition_nonroot c r hr
    have ab : a ≠ b := fun e => diff (congrArg (fun i => c.val (some i)) e)
    have az : a ≠ z := fun e => ar ((congrArg (fun i => c.val (some i)) e).trans hz)
    have bz : b ≠ z := fun e => br ((congrArg (fun i => c.val (some i)) e).trans hz)
    have ht : 3 ≤ ({a,b,z} : Finset A).card := Finset.two_lt_card.mpr
      ⟨a,by simp,b,by simp,z,by simp,ab,az,bz⟩
    refine ⟨z,⟨{a,b,z},ht⟩,rfl,(fColumn_one_iff _ _).mpr ?_⟩
    change (fun i => c.val (some i)) '' (({a,b,z} : Finset A) : Set A) = _
    rw [Finset.coe_insert,Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,
      Set.image_insert_eq,Set.image_singleton,colorsXYZ, hz]
    exact ⟨ha,hb,hr,diff,ar,br⟩

private theorem recoverActive (c d : RootedPartition A)
    (e : fColumn c = fColumn d) (x : A) (hx : c.val (some x) ≠ 0) :
    d.val (some x) ≠ 0 := by
  have other : ∀ i : Fin 4, ∃ j : Fin 4, j ≠ 0 ∧ i ≠ j := by decide
  obtain ⟨r,hr,dif⟩ := other (c.val (some x))
  obtain ⟨y,hy⟩ := partition_nonroot c r hr
  have h := (pair_iff c x y).mpr (by rw [hy]; exact ⟨hx,hr,dif⟩)
  rw [e] at h
  exact ((pair_iff d x y).mp h).1

private theorem recoverDistinct (c d : RootedPartition A)
    (e : fColumn c = fColumn d) (x y : Option A) (h : c.val x ≠ c.val y) :
    d.val x ≠ d.val y := by
  have nz (i : Option A) : c.val i ≠ 0 ↔ d.val i ≠ 0 := by
    cases i with
    | none => rw [c.property.1, d.property.1]
    | some a => exact ⟨recoverActive _ _ e a, recoverActive _ _ e.symm a⟩
  intro de
  have xn : c.val x ≠ 0 := by
    intro ex
    have yn : c.val y ≠ 0 := fun ey => h (ex.trans ey.symm)
    exact (nz x).mpr (de.symm ▸ (nz y).mp yn) ex
  have yn : c.val y ≠ 0 := (nz y).mpr (de ▸ (nz x).mp xn)
  cases x with
  | none => exact xn c.property.1
  | some a =>
    cases y with
    | none => exact yn c.property.1
    | some b =>
      have test := (pair_iff c a b).mpr ⟨xn,yn,h⟩
      rw [e] at test
      exact ((pair_iff d a b).mp test).2.2 de

private theorem test_invariant (c d : RootedPartition A)
    (e : samePartition c d) (T : PsiIndex A) (ht : fColumn c T = 1) :
    fColumn d T = 1 := by
  rw [fColumn_one_iff] at ht ⊢
  have active (r : Fin 4) : r ∈ ({1,2,3} : Set (Fin 4)) ↔ r ≠ 0 := by
    fin_cases r <;> decide
  have nz (x : Option A) : c.val x ≠ 0 ↔ d.val x ≠ 0 := by
    have h := e x none
    rw [c.property.1,d.property.1] at h
    exact not_congr h
  apply Set.Subset.antisymm
  · rintro _ ⟨i,hi,rfl⟩
    refine (active _).mpr ((nz _).mp ((active _).mp ?_))
    rw [← ht]
    exact ⟨i,hi,rfl⟩
  · intro j hj
    obtain ⟨x, rfl⟩ := d.property.2 j
    have h : c.val x ∈ ({1,2,3} : Set (Fin 4)) := (active _).mpr ((nz _).mpr ((active _).mp hj))
    rw [← ht] at h
    obtain ⟨i,hi,eq⟩ := h
    exact ⟨i,hi,(e _ x).mp eq⟩

theorem fColumn_eq_iff (c d : RootedPartition A) :
    fColumn c = fColumn d ↔ samePartition c d := by
  constructor
  · intro e i j
    exact ⟨fun h => by_contra fun ne => recoverDistinct _ _ e.symm i j ne h,
           fun h => by_contra fun ne => recoverDistinct _ _ e i j ne h⟩
  · intro e
    funext T
    by_cases one : fColumn c T = 1
    · exact one.trans (test_invariant c d e T one).symm
    have no : fColumn d T ≠ 1 := fun h => one (test_invariant d c
      (fun i j => (e i j).symm) T h)
    simp only [Ne, fColumn_one_iff] at one no
    rw [fColumn, fColumn, if_neg one, if_neg no]

theorem asCol_eq_iff [Fintype A] (c d : RootedPartition A) :
    asCol A c = asCol A d ↔ samePartition c d := by
  rw [Subtype.ext_iff]
  exact fColumn_eq_iff c d

theorem asCol_surjective (A : Type*) [Fintype A] : Function.Surjective (asCol A) := by
  rintro ⟨u, hu⟩
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu
  exact ⟨c, rfl⟩

#print axioms asCol_eq_iff
#print axioms asCol_surjective
end ConcreteF
