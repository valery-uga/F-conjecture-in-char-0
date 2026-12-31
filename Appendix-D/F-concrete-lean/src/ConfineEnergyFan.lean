import ConfineEnergyLower
import StarsLone

/-! # A sampled line and the full transverse list at a fixed label -/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Confine

variable {k A : Type*} [Field k] [Fintype A] {d : ℕ} {w : k}
    {b l : RatFunc k} {j m : Fin 4}

def Ready (j : Fin 4) (r : RatFunc k) (F : A → RatFunc k) (χ : RatFunc k → Fin 4) :=
  χ r = j ∧ (∃ a, χ (F a) = 1) ∧ ∀ a, χ (F a) = j → F a = r

def rename (p q : Paint) : Paint :=
  ⟨p.val.trans q.val,by simp only [Equiv.trans_apply,p.property,q.property]⟩

theorem trial_geometry (T : Table k) (test : T.tests w d)
    (expanded : (T.expand w d).card ≤ 2*T.core.card)
    (p q : Paint) (q1 : q.val j = 1) (q2 : q.val m = 2) (q3 : q.val 1 = 3)
    (hl : l ≠ 0) (u v : RatFunc k)
    (B : A → RatFunc k) (F : A → A → RatFunc k)
    (mb : ∀ a, B a ∈ opSet w d) (mf : ∀ a c, F a c ∈ opSet w d)
    (pb : ∀ a, B a ∈ sectionPlane b l) (pf : ∀ a c, F a c ∈ sectionPlane b l)
    (lb : ∀ a c, runs (B a) u (B c)) (lf : ∀ a c, runs (B a) v (F a c))
    (Z : T.Rows (T.expand w d) → A → A → ℝ)
    (ok : ∀ i a, left (Z i) a →
      Ready j (B a) (F a) (p.val ∘ T.χ (T.expand w d) i)) :
    TrialBound (T.W (T.expand w d)) (fun i a => p.val (T.χ (T.expand w d) i (B a)) = j)
      (fun i a => p.val (T.χ (T.expand w d) i (B a)) = m) Z := by
  intro N a s
  let U := T.expand w d
  let S := Finset.univ.image (B ∘ s) ∪ Finset.univ.image (F a)
  let P := fun χ => Stars.lone (B a) S ((rename p q).val ∘ χ)
  have bound : mass (T.W U) (fun i => P (T.χ U i)) ≤ 2 := by
    apply (T.expanded_le _ P zero_le_one expanded ?_).trans (by norm_num)
    intro g hg
    apply Stars.lone_bound (y := B a+u) (z := B a+v) (test g hg) T.nn (rename p q)
    · refine Finset.insert_subset (mb a) ?_
      intro r hr
      rcases Finset.mem_union.mp hr with e|e
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
        exact mb _
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
      exact mf _ _
    · refine ⟨b,l,hl,?_⟩
      rintro ⟨r,hr⟩
      rcases Finset.mem_insert.mp hr with rfl|h
      · exact pb _
      rcases Finset.mem_union.mp h with e|e
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
        exact pb _
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
      exact pf _ _
    · intro r hr
      simp only [add_sub_cancel_left]
      rcases Finset.mem_union.mp hr with e|e
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
        exact ⟨u,by simp,lb a _⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
      exact ⟨v,by simp,lf a _⟩
  refine le_trans (mass_mono (T.W_nn U) ?_) bound
  rintro i ⟨hi,no,⟨t,yes⟩⟩
  obtain ⟨center,⟨c,one⟩,only⟩ := ok i a hi
  let χ := p.val ∘ T.χ U i
  change Stars.lone (B a) S (q.val ∘ χ)
  refine ⟨(congrArg q.val center).trans q1,⟨B (s t),Finset.mem_union_left _
    (Finset.mem_image_of_mem (B ∘ s) (Finset.mem_univ t)),(congrArg q.val yes).trans q2⟩,
    ⟨F a c,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      (congrArg q.val one).trans q3⟩,?_⟩
  intro r hr eq
  have name : χ r = j := q.val.injective (eq.trans q1.symm)
  rcases Finset.mem_union.mp hr with e|e
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
    exact False.elim (no i name)
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
  exact only i name

def leftPaint : Paint := ⟨(Equiv.swap 1 2).trans (Equiv.swap 2 3),by decide⟩
def rightPaint : Paint := ⟨Equiv.swap 1 3,by decide⟩

#print axioms trial_geometry
end ConcreteF.Confine
