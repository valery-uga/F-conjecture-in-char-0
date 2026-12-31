import FolnerTable

/-!
# Absolute losses for transport between finite cores

Moving one supported event costs at most its per-slice bound divided
by d. The *same* allowance controls deletion of all outgoing boundary
slices at once. The incoming variant is independent of how deep the
inverses of the motions are in the arithmetic filtration.
-/

open Finset
open scoped Classical
open RationalSections RationalSections.Compactness RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.Table

variable {k : Type*} [Field k]
variable (T : Table k) (w : k) (d : ℕ)

/-- All requested moves stay on the core. -/
def safeOut : Finset (Posn k) :=
  T.core.filter fun x => ∀ g ∈ pool w d, g*x ∈ T.core

/-- All requested moves have their inverse images on the core. -/
def safeIn : Finset (Posn k) :=
  T.core.filter fun x => ∀ g ∈ pool w d, g⁻¹*x ∈ T.core

variable {T w d} {g : Posn k} {C : ℝ}

theorem safeOut_subset : T.safeOut w d ⊆ T.core := filter_subset _ _
theorem safeIn_subset : T.safeIn w d ⊆ T.core := filter_subset _ _

theorem safeOut_stays (hg : small w d g) {x} (hx : x ∈ T.safeOut w d) :
    g*x ∈ T.core :=
  (mem_filter.mp hx).2 g (mem_pool.mpr hg)

theorem safeIn_stays (hg : small w d g) {x} (hx : x ∈ T.safeIn w d) :
    g⁻¹*x ∈ T.core :=
  (mem_filter.mp hx).2 g (mem_pool.mpr hg)

theorem Boundary.out_count (hb : T.Boundary w d) :
    d * (T.core \ T.safeOut w d).card ≤ T.core.card := by
  let L := fun g : Posn k => T.core.filter fun x => g*x ∉ T.core
  have h : T.core \ T.safeOut w d ⊆ (pool w d).biUnion L := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    by_contra no
    apply b
    refine mem_filter.mpr ⟨a,fun g hg => ?_⟩
    by_contra h
    exact no (mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨a,h⟩⟩)
  exact (Nat.mul_le_mul_left d ((card_le_card h).trans card_biUnion_le)).trans hb

theorem exit_entry (F : Finset (Posn k)) (g : Posn k) :
    (F.filter fun x => g⁻¹*x ∉ F).card = (F.filter fun x => g*x ∉ F).card := by
  let V := F.image (fun x => g*x)
  have eq : (F.filter fun x => g⁻¹*x ∉ F) = F \ V := by
    ext x
    rw [mem_filter,mem_sdiff]
    have iff : x ∈ V ↔ g⁻¹*x ∈ F := by
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        rwa [inv_mul_cancel_left]
      exact fun h => mem_image.mpr ⟨_,h,mul_inv_cancel_left _ _⟩
    rw [iff]
  have card : F.card = V.card := (card_image_of_injective F (Equiv.mulLeft g).injective).symm
  rw [eq,card_sdiff_comm card]
  symm
  apply card_bij (fun x _ => g*x)
  · intro x h
    obtain ⟨hx,hn⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ hx,hn⟩
  · exact fun _ _ _ _ h => mul_left_cancel h
  · intro x hx
    obtain ⟨h,hn⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact ⟨y,mem_filter.mpr ⟨hy,hn⟩,rfl⟩

theorem Boundary.in_count (hb : T.Boundary w d) :
    d * (T.core \ T.safeIn w d).card ≤ T.core.card := by
  let L := fun g : Posn k => T.core.filter fun x => g⁻¹*x ∉ T.core
  have h : T.core \ T.safeIn w d ⊆ (pool w d).biUnion L := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    by_contra no
    apply b
    refine mem_filter.mpr ⟨a,fun g hg => ?_⟩
    by_contra h
    exact no (mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨a,h⟩⟩)
  refine (Nat.mul_le_mul_left d ((card_le_card h).trans card_biUnion_le)).trans ?_
  simpa only [L,exit_entry,Boundary] using hb

theorem charge_mono_slices (T : Table k) (Q : T.Point → Prop) {U V : Finset (Posn k)}
    (h : U ⊆ V) : T.charge U Q ≤ T.charge V Q :=
  div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => mass_nn T.nn _)) (Nat.cast_nonneg _)

theorem remove_affordable (hd : 0 < d) {U : Finset (Posn k)} (hu : U ⊆ T.core)
    (hcost : d * (T.core \ U).card ≤ T.core.card) (Q : T.Point → Prop)
    (hC : 0 ≤ C) (h : ∀ g ∈ T.core, mass T.weights (fun i => Q (g,i)) ≤ C) :
    T.charge T.core Q ≤ T.charge U Q + C/d := by
  have p : 0 < (T.core.card : ℝ) := by exact_mod_cast card_pos.mpr T.nonempty
  have q : 0 < (d : ℝ) := by exact_mod_cast hd
  have b : (d : ℝ) * ↑(T.core \ U).card ≤ T.core.card := by exact_mod_cast hcost
  have r := T.remove_slices (U := U) Q (fun x hx => h _ (mem_sdiff.mp hx).1)
  rw [inter_eq_right.mpr hu] at r
  refine r.trans (add_le_add le_rfl ((div_le_div_iff₀ p q).mpr ?_))
  calc
    _ = C * ((d : ℝ) * ↑(T.core \ U).card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b hC

theorem Boundary.remove_out (hb : T.Boundary w d) (hd : 0 < d) (Q : T.Point → Prop)
    (hC : 0 ≤ C) (h : ∀ g ∈ T.core, mass T.weights (fun i => Q (g,i)) ≤ C) :
    T.charge T.core Q ≤ T.charge (T.safeOut w d) Q + C/d :=
  remove_affordable hd safeOut_subset hb.out_count Q hC h

theorem Boundary.remove_in (hb : T.Boundary w d) (hd : 0 < d) (Q : T.Point → Prop)
    (hC : 0 ≤ C) (h : ∀ g ∈ T.core, mass T.weights (fun i => Q (g,i)) ≤ C) :
    T.charge T.core Q ≤ T.charge (T.safeIn w d) Q + C/d :=
  remove_affordable hd safeIn_subset hb.in_count Q hC h

/-- One-sided comparison for a whole collection of tagged subevents,
all transported by the same map. -/
theorem Boundary.move_le (hb : T.Boundary w d) (hd : 0 < d) (hg : small w d g)
    (Q : T.Point → Prop) (hC : 0 ≤ C)
    (h : ∀ x ∈ T.core, mass T.weights (fun i => Q (x,i)) ≤ C) :
    T.charge T.core Q ≤ T.charge T.core (fun s => Q (T.act g s)) + C/d := by
  rw [← T.change_position]
  refine (hb.remove_in hd Q hC h).trans (add_le_add (T.charge_mono_slices _ ?_) le_rfl)
  exact fun x hx => mem_image.mpr ⟨_,safeIn_stays hg hx,mul_inv_cancel_left _ _⟩

theorem Boundary.move_ge (hb : T.Boundary w d) (hd : 0 < d) (hg : small w d g)
    (Q : T.Point → Prop) (hC : 0 ≤ C)
    (h : ∀ x ∈ T.core, mass T.weights (fun i => Q (g*x,i)) ≤ C) :
    T.charge T.core (fun s => Q (T.act g s)) ≤ T.charge T.core Q + C/d := by
  refine (hb.remove_out hd (fun s => Q (T.act g s)) hC h).trans (add_le_add ?_ le_rfl)
  rw [← T.change_position]
  refine T.charge_mono_slices _ ?_
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact safeOut_stays hg hy

theorem Boundary.move_abs (hb : T.Boundary w d) (hd : 0 < d) (hg : small w d g)
    (Q : T.Point → Prop) (hC : 0 ≤ C)
    (h : ∀ x ∈ T.expand w d, mass T.weights (fun i => Q (x,i)) ≤ C) :
    |T.charge T.core Q - T.charge T.core (fun s => Q (T.act g s))| ≤ C/d := by
  apply abs_sub_le_iff.mpr
  constructor
  · exact sub_le_iff_le_add'.mpr (hb.move_le hd hg Q hC (fun x hx =>
      h x (mem_image₂.mpr ⟨1,mem_pool.mpr (small.one _ _),x,hx,one_mul x⟩)))
  · exact sub_le_iff_le_add'.mpr (hb.move_ge hd hg Q hC (fun x hx =>
      h _ (mem_image₂.mpr ⟨g,mem_pool.mpr hg,x,hx,rfl⟩)))

/-- Partial support in an anchor test suffices, even if the rest of the
finite coloring law has very large total weight. -/
theorem Boundary.anchor_abs (hb : T.Boundary w d) (test : T.tests w d)
    (hd : 0 < d) (hg : small w d g) (Q : T.Point → Prop) {t : Finset (RatFunc k)}
    (inc : t ⊆ opSet w d)
    (supp : ∀ s : T.Point, s.1 ∈ T.expand w d → Q s → seen t (T.read s)) :
    |T.charge T.core Q - T.charge T.core (fun s => Q (T.act g s))| ≤ H t/d := by
  refine hb.move_abs hd hg Q (Nat.cast_nonneg _) ?_
  intro x hx
  exact (mass_mono T.nn (fun i => supp (x,i) hx)).trans_eq (test x hx _ inc)

#print axioms Boundary.remove_out
#print axioms Boundary.remove_in
#print axioms Boundary.move_abs
#print axioms Boundary.anchor_abs
end ConcreteF.Table
