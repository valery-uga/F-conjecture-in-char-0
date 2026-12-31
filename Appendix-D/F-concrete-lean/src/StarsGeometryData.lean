import StarsFrame
import FRMomEnergyRare

/-!
# Re-indexing the two stars by actual marks

The type of probe labels is the subtype of the marked set itself, so
collisions can never cause an extra multiplicity in a row or in the count
of active probes.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Stars
noncomputable section
namespace ConcreteF.Row
variable {k H J : Type*} [Field k] {w : k} {b N : ℕ}

set_option maxHeartbeats 2500000 in
theorem star_repaint : ∀ x y z : Fin 4, TriEnergy.tricolor x y z →
    ∃ p : Paint, p.val x = 1 ∧ p.val y = 2 ∧ p.val z = 3 := by
  decide +kernel

def overpaint (p q : Paint) : Paint :=
  ⟨p.val.trans q.val,by simp only [Equiv.trans_apply,p.property,q.property]⟩

theorem overpaint_ne (p q : Paint) (x : Fin 4) :
    (overpaint p q).val x ≠ 0 ↔ p.val x ≠ 0 := by
  change q.val (p.val x) ≠ 0 ↔ _
  exact not_congr ⟨fun a => q.val.injective (a.trans q.property.symm),
    fun a => by rw [a,q.property]⟩

def vertex (o v h : RatFunc k) (r : H → k) (W : J → Witness H k) (i : J) :=
  basePoint o v h (r (W i).r) (W i).t

def probes (o v h : RatFunc k) (r : H → k) (W : J → Witness H k) (i j l : J)
    (N : ℕ) : Finset (RatFunc k) :=
  marks (vertex o v h r W i) (vertex o v h r W j) (vertex o v h r W l) N

theorem chooseSpots (o v h : RatFunc k) (r : H → k) (W : J → Witness H k) (i j l : J)
    (ht : ∀ j, RatFunc.C (W j).t ∈ opSet w b)
    (rows : ∀ a ∈ starRows (r (W i).r) (r (W j).r) (r (W l).r) N, ∃ d, r d = a) :
    ∃ S : ↥(probes o v h r W i j l N) → Spot H k,
      (∀ y, basePoint o v h (r (S y).r) (S y).t = y.val) ∧
      ∀ y, RatFunc.C (S y).t ∈ opSet w (b+N+3) := by
  let P := probes o v h r W i j l N
  have spot (y : ↥P) : ∃ s : Spot H k,
      basePoint o v h (r s.r) s.t = y.val ∧ RatFunc.C s.t ∈ opSet w (b+N+3) := by
    obtain ⟨a,ha,t,hs,eq⟩ := mark_coordinates o v h (r (W i).r) (r (W j).r)
      (r (W l).r) (W i).t (W j).t (W l).t N y.property
    obtain ⟨d,rfl⟩ := rows a ha
    exact ⟨⟨d,t⟩,eq,starRows_depth (ht i) (ht j) (ht l) hs⟩
  choose S e t using spot
  exact ⟨S,e,t⟩

theorem spots_fiber (o v h : RatFunc k) (r : H → k) (W : J → Witness H k) (i j l : J)
    (inj : Function.Injective r) (iv : ∀ c : k, v ≠ RatFunc.C c * h)
    (ij : (W i).r ≠ (W j).r) (il : (W i).r ≠ (W l).r)
    (S : ↥(probes o v h r W i j l N) → Spot H k)
    (eq : ∀ y, basePoint o v h (r (S y).r) (S y).t = y.val)
    (d : H) : (Finset.univ.filter fun y => (S y).r = d).card ≤ 2 := by
  let P := probes o v h r W i j l N
  have hy : ¬runs (vertex o v h r W i) h (vertex o v h r W j) :=
    transverse_base o v h iv (inj.ne ij) _ _
  have hz : ¬runs (vertex o v h r W i) h (vertex o v h r W l) :=
    transverse_base o v h iv (inj.ne il) _ _
  let D := Finset.univ.filter fun y => (S y).r = d
  have sub : D.image Subtype.val ⊆ P.filter (runs (o+RatFunc.C (r d)*v) h) := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    refine Finset.mem_filter.mpr ⟨y.property,(S y).t,?_⟩
    have e := (eq y).symm
    rw [basePoint,(Finset.mem_filter.mp hy).2] at e
    exact e
  exact (Finset.card_image_of_injective D Subtype.val_injective).symm.le.trans
    ((Finset.card_le_card sub).trans (marks_two_per_row hy hz _ _))

theorem crowded_of_probes (T : Table k) (U : Finset (Posn k)) (o v h : RatFunc k)
    (r : H → k) (p q : Paint) {P : Finset (RatFunc k)} (S : ↥P → Spot H k)
    (eq : ∀ y, basePoint o v h (r (S y).r) (S y).t = y.val)
    (b : T.Rows U) {M : ℕ}
    (ab : M < (P.filter fun x => ((overpaint p q).val ∘ T.χ U b) x ≠ 0).card) :
    Crowded (color T U o v h r p) S M b := by
  let D := Finset.univ.filter fun y => color T U o v h r p (S y).r (S y).t b ≠ 0
  refine ab.trans_le ((Finset.card_le_card (t := D.image Subtype.val) ?_).trans
    Finset.card_image_le)
  intro x hx
  obtain ⟨m,a⟩ := Finset.mem_filter.mp hx
  let y : ↥P := ⟨x,m⟩
  refine Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
  unfold color full
  rw [eq y]
  exact (overpaint_ne p q _).mp a

#print axioms chooseSpots
#print axioms spots_fiber
#print axioms crowded_of_probes
end ConcreteF.Row
