import TableExpanded
import LocalCounts

/-! # A lone center on two lines in a finite frame

The restricted height identity applies after any naming of the three
active colors. This version bounds each slice of the enlarged table by
one, hence the union of all slices in that enlargement by two.
-/
open Set MeasureTheory
open scoped Classical ENNReal
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final
noncomputable section
namespace ConcreteF.Stars

variable {k I : Type*} [Field k] [Fintype I]
  {S : Finset (RatFunc k)} {wt : I → ℝ} {χ : I → RatFunc k → Fin 4}

def lone (x : RatFunc k) (s : Finset (RatFunc k)) (c : RatFunc k → Fin 4) :=
  c x = 1 ∧ (∃ y ∈ s, c y = 2) ∧ (∃ z ∈ s, c z = 3) ∧
    ∀ r ∈ s, c r = 1 → r = x

theorem lone_proper {x : RatFunc k} {s : Finset (RatFunc k)}
    {c : RatFunc k → Fin 4} (h : lone x s c) : ∃ t, seen t c := by
  obtain ⟨hx,⟨y,_,hy⟩,⟨z,_,hz⟩,_⟩ := h
  refine ⟨{x,y,z},?_⟩
  rw [seen_image]
  simp only [Finset.coe_insert,Finset.coe_singleton,image_insert_eq,image_singleton,hx,hy,hz]

/-- Dirac summands at the rows in the event suffice for a lower bound.
This needs no countability condition on the field. -/
theorem array_lower (hw : ∀ i, 0 ≤ wt i) (P : (RatFunc k → Fin 4) → Prop)
    (hp : ∀ x, P x → ∃ t, seen t x) :
    ENNReal.ofReal (mass wt (fun i => P (χ i))) ≤
      arrayMass wt χ {x | P x.val} := by
  rw [arrayMass, Measure.finsetSum_apply, mass,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) (flag_nn _))]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : P (χ i)
  · have e := hp _ hi
    have mem : (⟨χ i,e⟩ : ColorSpace k) ∈ {x : ColorSpace k | P x.val} := hi
    rw [dif_pos e,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem mem,
      flag_true hi, mul_one, mul_one]
  rw [flag_false hi,mul_zero,ENNReal.ofReal_zero]
  exact bot_le

theorem paint_law (h : ArrayLaw S wt χ) (p : Paint) :
    ArrayLaw S wt (fun i => p.val ∘ χ i) := by
  intro s hs
  rw [← h s hs]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun b : Prop => wt i * flag b) (propext (paint_iff p s _))

theorem lone_bound (h : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (p : Paint) {x y z : RatFunc k} {s : Finset (RatFunc k)}
    (hs : insert x s ⊆ S)
    (pl : inPlane (fun t : ↥(insert x s) => t.val))
    (line : (s : Set _) ⊆ onRays x {y-x,z-x}) :
    mass wt (fun i => lone x s (p.val ∘ χ i)) ≤ 1 := by
  have hb := ConcreteF.hit_bound ((paint_law h p).correct hw) x _ s hs pl line
  have hh := array_lower (χ := fun i => p.val ∘ χ i) hw (lone x s) (fun _ => lone_proper)
  have bound : (({y-x,z-x} : Finset (RatFunc k)).card:ℝ) - 1 ≤ 1 := by
    have t : (({y-x,z-x} : Finset (RatFunc k)).card:ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_insert_le (y-x) {z-x}).trans (by simp)
    linarith
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp
    ((hh.trans hb).trans (ENNReal.ofReal_le_ofReal bound))

variable {N : ℕ}

def ray (x y : RatFunc k) (r : k) := x + RatFunc.C r * (y-x)
def factor (k : Type*) [Field k] (i : Fin N) : k := ↑(i.val + 1)
def probe (x y : RatFunc k) (i : Fin N) := ray x y (factor k i)
def scaled (x y : RatFunc k) (i j : Fin N) := ray x y (factor k j / factor k i)
def marks (x y z : RatFunc k) (N : ℕ) :=
  let s := (Finset.univ : Finset (Fin N × Fin N))
  insert x ((s.image fun a => scaled x y a.1 a.2) ∪ s.image fun a => scaled x z a.1 a.2)

def sparse (x y z : RatFunc k) (M N : ℕ) (c : RatFunc k → Fin 4) :=
  c x = 1 ∧ c y = 2 ∧ c z = 3 ∧
    ((marks x y z N).filter fun a => c a ≠ 0).card ≤ M

def sample (x y z : RatFunc k) (s : Finset (Fin N)) :=
  s.image (probe x y) ∪ s.image (probe x z)

theorem sample_bound (h : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (p : Paint) {x y z b l : RatFunc k} (hl : l ≠ 0)
    (hx : x ∈ sectionPlane b l) (hy : y ∈ sectionPlane b l) (hz : z ∈ sectionPlane b l)
    (s : Finset (Fin N)) (hs : insert x (sample x y z s) ⊆ S) :
    mass wt (fun i => lone x (sample x y z s) (p.val ∘ χ i)) ≤ 1 := by
  apply lone_bound (y:=y) (z:=z) h hw p hs
  · refine ⟨b,l,hl,?_⟩
    rintro ⟨r,hr⟩
    change r ∈ sectionPlane b l
    rcases Finset.mem_insert.mp hr with rfl | g
    · exact hx
    rcases Finset.mem_union.mp g with h'|h'
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h'
      exact includes_run hx hy ⟨_,rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h'
      exact includes_run hx hz ⟨_,rfl⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with h'|h'
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h'
      exact ⟨_,Finset.mem_insert_self ..,_,rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h'
      exact ⟨z-x,by simp,_,rfl⟩

#print axioms lone_bound
#print axioms sample_bound
end ConcreteF.Stars
