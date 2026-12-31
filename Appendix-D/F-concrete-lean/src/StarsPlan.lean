import StarsExclusionAll
import StarsGeometry
import StarsScalarCost

/-!
# Selecting the triangle and extending its finite row list

All three nonroot colors can be tested by the same translated grid.
The declaration Witnessed records either three pairs on distinct rows,
or the exceptional horizontal triple with an inactive point off its row.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.LabelHeight RationalSections.Compactness
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Row

variable {k J : Type*} [Field k] {α : ℝ}

def Witnessed (W : J → Witness k k) : Prop :=
  covers W 1 ∧ covers W 2 ∧ (covers W 3 ∨ ∃ j, Exception W id 0 j)

theorem choose_star {W : J → Witness k k} (hw : Witnessed W) :
    ∃ i j l, (W i).r ≠ (W j).r ∧ (W i).r ≠ (W l).r ∧
      ∃ q : Paint, q.val (W i).c = 1 ∧ q.val (W j).c = 2 ∧ q.val (W l).c = 3 := by
  obtain ⟨j,l,jl,n⟩ := hw.1
  have ex : ∃ i, (W i).c = 1 := by
    obtain ⟨u,v,_,nk⟩ := hw.2.1
    rcases nk.1 with no|e|e
    · contradiction
    · exact ⟨u,e⟩
    · exact ⟨v,e⟩
  obtain ⟨i,ci⟩ := ex
  have tri : TriEnergy.tricolor (W i).c (W j).c (W l).c := ci.symm ▸ n
  by_cases ij : (W i).r = (W j).r
  · refine ⟨l,j,i,jl.symm,(ij.trans_ne jl).symm,star_repaint _ _ _ ?_⟩
    unfold TriEnergy.tricolor at *
    tauto
  by_cases il : (W i).r = (W l).r
  · refine ⟨j,i,l,Ne.symm ij,jl, star_repaint _ _ _ ?_⟩
    unfold TriEnergy.tricolor at *
    tauto
  exact ⟨i,j,l,ij,il,star_repaint _ _ _ tri⟩

theorem n_five (ha : α ∈ Set.Ioc (0:ℝ) 1) : 5 ≤ Sc.N α := by
  have le : (1:ℝ) ≤ Sc.M α := by exact_mod_cast Sc.m_pos ha
  have pow : (1:ℝ) ≤ (Sc.M α:ℝ)^3 := one_le_pow₀ le
  have cap := (Sc.cap ha).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ha.2)
  exact_mod_cast (show (5:ℝ) ≤ Sc.N α by linarith only [pow,cap])

theorem min_rows [CharZero k] (ha : α ∈ Set.Ioc (0:ℝ) 1)
    {x y : k} (ne : x ≠ y) (z : k) : 5 ≤ (starRows x y z (Sc.N α)).card := by
  let i : Fin (Sc.N α) := ⟨0,Sc.n_pos ha⟩
  let F := fun j => starStep x y (i,j)
  have inj : Function.Injective F := by
    intro j l e
    have h := mul_right_cancel₀ (sub_ne_zero.mpr ne.symm)
      (add_left_cancel (show x + _ = x + _ from e))
    exact Stars.factor_inj k ((div_left_inj' (Stars.factor_ne k i)).mp h)
  have sub : Finset.univ.image F ⊆ starRows x y z (Sc.N α) := by
    intro u hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_insert_of_mem (Finset.mem_union.mpr
      (.inl (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _,rfl⟩)))
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at bound
  exact (n_five ha).trans bound

variable [Fintype J]

def rowList (W : J → Witness k k) (i j l : J) (α : ℝ) :=
  enlargedRows (fun t => (W t).r) (W i).r (W j).r (W l).r (Sc.N α)

def indexed (W : J → Witness k k) (i j l : J) (α : ℝ) (t : J) :
    Witness ↥(rowList W i j l α) k :=
  ⟨⟨⟨(W t).r,enlarged_orig (fun t => (W t).r) _ _ _ _ t⟩,(W t).t⟩,(W t).c⟩

theorem indexed_ne (W : J → Witness k k) (i j l : J) (α : ℝ) {t u : J}
    (ne : (W t).r ≠ (W u).r) :
    (indexed W i j l α t).r ≠ (indexed W i j l α u).r :=
  fun e => ne (congrArg Subtype.val e)

theorem indexed_cover (W : J → Witness k k) (i j l : J) (α : ℝ)
    {c : Fin 4} (hc : covers W c) : covers (indexed W i j l α) c := by
  obtain ⟨u,v,ne,n⟩ := hc
  exact ⟨u,v,indexed_ne _ _ _ _ _ ne,n⟩

theorem indexed_alt {W : J → Witness k k} (hw : Witnessed W) (i j l : J)
    (hn : 5 ≤ Fintype.card ↥(rowList W i j l α)) :
    Alternatives Subtype.val (indexed W i j l α) := by
  refine ⟨indexed_cover _ _ _ _ _ hw.1,indexed_cover _ _ _ _ _ hw.2.1,?_⟩
  rcases hw.2.2 with h3|⟨t,e⟩
  · exact .inl (indexed_cover _ _ _ _ _ h3)
  let z : ↥(rowList W i j l α) := ⟨0,Finset.mem_insert_self _ _⟩
  refine .inr ⟨hn,z,t,rfl,?_,fun h => e.other (congrArg Subtype.val h),e.inactive⟩
  intro c hc
  obtain ⟨u,h1,h2⟩ := e.named c hc
  exact ⟨u,Subtype.ext h1,h2⟩

theorem listed_probe {W : J → Witness k k} {i j l : J} {t : k}
    (ht : t ∈ starRows (W i).r (W j).r (W l).r (Sc.N α)) :
    t ∈ rowList W i j l α :=
  enlarged_probe _ ht

theorem listed_min [CharZero k] {W : J → Witness k k} {i j l : J}
    (ha : α ∈ Set.Ioc (0:ℝ) 1) (ij : (W i).r ≠ (W j).r) :
    5 ≤ Fintype.card ↥(rowList W i j l α) := by
  rw [Fintype.card_coe]
  exact (min_rows ha ij (W l).r).trans (Finset.card_le_card (fun _ ht => listed_probe ht))

theorem listed_max {W : J → Witness k k} (i j l : J) (α : ℝ) :
    Fintype.card ↥(rowList W i j l α) ≤ Fintype.card J + (2*(Sc.N α)^2+1)+1 := by
  rw [Fintype.card_coe]
  exact enlarged_card _ _ _ _ _

theorem listed_depth {W : J → Witness k k} {w : k} {b : ℕ}
    (hr : ∀ t, RatFunc.C (W t).r ∈ opSet w b)
    (i j l : J) (α : ℝ) (u : ↥(rowList W i j l α)) :
    RatFunc.C u.val ∈ opSet w (b+Sc.N α+3) :=
  enlarged_depth (r:=fun t => (W t).r) hr (hr i) (hr j) (hr l) u.property

#print axioms choose_star
#print axioms indexed_alt
#print axioms listed_min
#print axioms listed_max
#print axioms listed_depth
end ConcreteF.Row
