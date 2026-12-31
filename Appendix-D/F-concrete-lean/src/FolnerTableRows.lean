import FolnerTableShuffle
import LocalHesseArray

/-! Boundary control on finite rows after discarding all unsafe positions. -/

open Finset
open scoped Classical
open RationalSections RationalSections.Compactness RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.Table

variable {k : Type*} [Field k]
variable {T : Table k} {w : k} {d : ℕ} {C : ℝ}

/-- An event on the core can be arbitrary within the per-position budget C. -/
theorem unsafe_mass {U : Finset (Posn k)} (hd : 0 < d)
    (hu : U ⊆ T.core) (bound : d * (T.core \ U).card ≤ T.core.card)
    (Q : T.Active → Prop) (hC : 0 ≤ C)
    (per : ∀ x : ↥T.core, mass T.weights (fun i => Q (x,i)) ≤ C) :
    mass T.wt (fun s => Q s ∧ s.1.val ∉ U) ≤ C / d := by
  let L := fun y : T.Point => ∃ hx : y.1 ∈ T.core, Q (⟨y.1,hx⟩,y.2) ∧ y.1 ∉ U
  have b : ∀ x ∈ T.core, mass T.weights (fun i => L (x,i)) ≤ C := by
    intro x hx
    exact (mass_mono T.nn (P := fun i => L (x,i))
      (Q := fun i => Q (⟨x,hx⟩,i)) (fun _ h => by obtain ⟨_,t,_⟩ := h; exact t)).trans
        (per ⟨x,hx⟩)
  have z : T.charge U L = 0 := by
    unfold charge
    rw [sum_eq_zero,zero_div]
    intro x hx
    unfold mass
    apply sum_eq_zero
    intro i _
    have v : ¬L (x,i) := by rintro ⟨_,_,h⟩; exact h hx
    rw [flag_false v,mul_zero]
  have le := remove_affordable hd hu bound L hC b
  rw [z,zero_add,T.charge_eq] at le
  refine (mass_mono T.wt_nn ?_).trans le
  exact fun s h => ⟨s.1.property,h⟩

theorem Boundary.unsafe_in (hb : T.Boundary w d) (hd : 0 < d)
    (Q : T.Active → Prop) (hC : 0 ≤ C)
    (per : ∀ x : ↥T.core, mass T.weights (fun i => Q (x,i)) ≤ C) :
    mass T.wt (fun s => Q s ∧ s.1.val ∉ T.safeIn w d) ≤ C / d :=
  unsafe_mass hd safeIn_subset hb.in_count Q hC per

theorem Boundary.unsafe_out (hb : T.Boundary w d) (hd : 0 < d)
    (Q : T.Active → Prop) (hC : 0 ≤ C)
    (per : ∀ x : ↥T.core, mass T.weights (fun i => Q (x,i)) ≤ C) :
    mass T.wt (fun s => Q s ∧ s.1.val ∉ T.safeOut w d) ≤ C / d :=
  unsafe_mass hd safeOut_subset hb.out_count Q hC per

theorem Boundary.anchor_in (hb : T.Boundary w d) (test : T.tests w d) (hd : 0 < d)
    (Q : T.Active → Prop) {t : Finset (RatFunc k)}
    (inc : t ⊆ opSet w d) (supp : ∀ s, Q s → seen t (T.colors s)) :
    mass T.wt (fun s => Q s ∧ s.1.val ∉ T.safeIn w d) ≤ H t / d := by
  refine hb.unsafe_in hd Q (Nat.cast_nonneg _) ?_
  intro x
  exact (mass_mono T.nn (fun i => supp (x,i))).trans_eq (test.on_core T x.property _ inc)

theorem Boundary.anchor_out (hb : T.Boundary w d) (test : T.tests w d) (hd : 0 < d)
    (Q : T.Active → Prop) {t : Finset (RatFunc k)}
    (inc : t ⊆ opSet w d) (supp : ∀ s, Q s → seen t (T.colors s)) :
    mass T.wt (fun s => Q s ∧ s.1.val ∉ T.safeOut w d) ≤ H t / d := by
  refine hb.unsafe_out hd Q (Nat.cast_nonneg _) ?_
  intro x
  exact (mass_mono T.nn (fun i => supp (x,i))).trans_eq (test.on_core T x.property _ inc)

theorem Boundary.odd_in (hb : T.Boundary w d) (test : T.tests w d) (hd : 0 < d)
    {z : k} {M : Mat3 k}
    (hz : z^3 = 1) (ne : z ≠ 1) (hm : retained z M)
    (hl : ∀ i, drawLabels z M i ∈ opSet w d) :
    mass T.wt (fun s => Blocks.parity (T.colors s ∘ drawLabels z M) ∧
      s.1.val ∉ T.safeIn w d) ≤ 4/d :=
  hb.unsafe_in hd _ (by norm_num) (fun x =>
    (array_draw_odd (test.on_core T x.property) T.nn hz ne hm hl).le)

/-- All placements individually retain odd mass at least 4 - 4/d
on the same family of positions, suitable for all the inverse moves. -/
theorem Boundary.odd_safe (hb : T.Boundary w d) (test : T.tests w d) (hd : 0 < d)
    {z : k} {M : Mat3 k}
    (hz : z^3 = 1) (ne : z ≠ 1) (hm : retained z M)
    (hl : ∀ i, drawLabels z M i ∈ opSet w d) :
    4 - 4/(d:ℝ) ≤ mass T.wt (fun s => Blocks.parity (T.colors s ∘ drawLabels z M) ∧
      s.1.val ∈ T.safeIn w d) := by
  let P := fun s : T.Active => Blocks.parity (T.colors s ∘ drawLabels z M)
  let Q := fun s : T.Active => s.1.val ∈ T.safeIn w d
  have split : (4:ℝ) ≤ mass T.wt (fun i => P i ∧ Q i) + mass T.wt (fun i => P i ∧ ¬Q i) := by
    rw [← array_draw_odd (T.law test) T.wt_nn hz ne hm hl]
    apply le_trans _ (mass_union_le T.wt_nn _ _)
    apply mass_mono T.wt_nn
    intro i h
    exact (Classical.em (Q i)).imp (fun q => ⟨h,q⟩) (fun q => ⟨h,q⟩)
  exact sub_le_iff_le_add.mpr (split.trans (add_le_add le_rfl (hb.odd_in test hd hz ne hm hl)))

#print axioms Boundary.unsafe_in
#print axioms Boundary.unsafe_out
#print axioms Boundary.anchor_in
#print axioms Boundary.odd_safe

end ConcreteF.Table
