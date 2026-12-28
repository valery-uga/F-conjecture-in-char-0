import FullProof

/-! Restricting a four-part partition to the retained labels and the root. -/

namespace ZeroMain
open RationalSections.LabelHeight

variable {A : Type*}

/-- The forgotten labels are removed, and the mark at infinity is kept. -/
def restrictColors (c : RootedPartition A) (T : PsiIndex A) : Option ↥T.val → Fin 4 :=
  c.val ∘ Option.map Subtype.val

/-- The restricted coloring gives a partition precisely when all four parts survive. -/
def restricted (c : RootedPartition A) (T : PsiIndex A)
    (h : Function.Surjective (restrictColors c T)) : RootedPartition ↥T.val :=
  ⟨restrictColors c T, c.property.1, h⟩

/-- The part containing infinity contains no other mark. -/
def rootSingleton (c : RootedPartition A) : Prop :=
  ∀ i : A, c.val (some i) ≠ 0

/-- Surviving with the root alone in its part is exactly the event R_T of §3. -/
theorem active_iff (c : RootedPartition A) (T : PsiIndex A) :
    (fun i => c.val (some i)) '' (T.val : Set A) = ({1,2,3} : Set (Fin 4)) ↔
      ∃ h : Function.Surjective (restrictColors c T), rootSingleton (restricted c T h) := by
  have active (r : Fin 4) : r ∈ ({1,2,3} : Set (Fin 4)) ↔ r ≠ 0 := by
    fin_cases r <;> decide
  constructor
  · intro e
    have h : Function.Surjective (restrictColors c T) := by
      intro r
      by_cases hr : r = 0
      · exact ⟨none, c.property.1.trans hr.symm⟩
      have mem : r ∈ (fun i => c.val (some i)) '' (T.val : Set A) := by
        rw [e, active]
        exact hr
      obtain ⟨i, hi, ir⟩ := mem
      exact ⟨some ⟨i, hi⟩, ir⟩
    refine ⟨h, fun i => (active (c.val (some i.val))).mp ?_⟩
    rw [← e]
    exact ⟨i.val, i.property, rfl⟩
  · rintro ⟨h, single⟩
    ext r
    rw [active]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact single ⟨i, hi⟩
    · intro hr
      obtain ⟨i, ir⟩ := partition_nonroot (restricted c T h) r hr
      exact ⟨i.val, i.property, ir⟩

/-- Naming the root part zero loses no partition. -/
theorem normalize_partition (b : Option A → Fin 4) (hb : Function.Surjective b) :
    ∃ (c : RootedPartition A) (e : Equiv.Perm (Fin 4)), c.val = e ∘ b := by
  let e := Equiv.swap (b none) 0
  exact ⟨⟨e ∘ b, Equiv.swap_apply_left _ _, e.surjective.comp hb⟩, e, rfl⟩

#print axioms active_iff
#print axioms normalize_partition
end ZeroMain
