import RayCountLower
import StarsLone

/-!
# Deterministic intersection bound on the expanded coloring table

Restrict the point-alone test to the rays named by an arbitrary subset A.
The argument permits an independent auxiliary scalar sample, and no bound
on the number of amplitudes per ray enters the conclusion.
-/

open scoped Classical ENNReal
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.RayCount

variable {k V I H : Type*} [Field k]

theorem lone_many {S : Finset (RatFunc k)} [Fintype I]
    {w : I → ℝ} {χ : I → RatFunc k → Fin 4}
    (law : ArrayLaw S w χ) (hw : ∀ i, 0 ≤ w i)
    (p : Paint) {x : RatFunc k} {s D : Finset (RatFunc k)}
    (hs : insert x s ⊆ S) (pl : inPlane (fun z : ↥(insert x s) => z.val))
    (line : (s : Set _) ⊆ onRays x D) :
    mass w (fun i => Stars.lone x s (p.val ∘ χ i)) ≤ (D.card : ℝ) := by
  have hb := ConcreteF.hit_bound ((Stars.paint_law law p).correct hw) x D s hs pl line
  have hh := Stars.array_lower (χ := fun i => p.val ∘ χ i) hw
    (Stars.lone x s) (fun _ => Stars.lone_proper)
  have bound : (D.card:ℝ) - 1 ≤ D.card := by linarith
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : (0:ℝ) ≤ (D.card:ℝ))).mp
    ((hh.trans hb).trans (ENNReal.ofReal_le_ofReal bound))

variable {w : k} {d : ℕ} (T : Table k)

/-- A group slice bound applied to the union of all amplitudes. -/
theorem selected (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (p : Paint) (o h x : RatFunc k) (hh : h ≠ 0)
    (hx : x ∈ opSet w d) (xf : x ∈ sectionPlane o h)
    (f : V → Finset (RatFunc k)) (dir : V → RatFunc k)
    (dep : ∀ i, f i ⊆ opSet w d)
    (plane : ∀ i, ∀ y ∈ f i, y ∈ sectionPlane o h)
    (rays : ∀ i, ∀ y ∈ f i, runs x (dir i) y) (A : Finset V) :
    mass (T.W (T.expand w d)) (fun j =>
       Stars.lone x (A.biUnion f) (p.val ∘ T.χ (T.expand w d) j)) ≤ 2 * (A.card:ℝ) := by
  refine T.expanded_le _ (fun c => Stars.lone x (A.biUnion f) (p.val ∘ c))
     (Nat.cast_nonneg _) size ?_
  intro g hg
  refine (lone_many (test g hg) T.nn p (D := A.image dir) ?_ ?_ ?_).trans ?_
  · intro y hy
    rcases Finset.mem_insert.mp hy with e|em
    · exact e ▸ hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp em
    exact dep i hi
  · refine ⟨o,h,hh,?_⟩
    rintro ⟨y,hy⟩
    change y ∈ sectionPlane o h
    rcases Finset.mem_insert.mp hy with rfl|em
    · exact xf
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp em
    exact plane i y hi
  · intro y hy
    obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hy
    exact ⟨dir i,Finset.mem_image_of_mem _ hi,rays i y mem⟩
  · exact Nat.cast_le.mpr (Finset.card_image_le (f := dir) (s := A))

variable [Fintype I] [Fintype H]

def joint (μ : I → ℝ) (ν : H → ℝ) (x : I × H) := μ x.1 * ν x.2

omit [Fintype I] [Fintype H] in
theorem joint_nn (μ : I → ℝ) (ν : H → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (x : I × H) : 0 ≤ joint μ ν x :=
  mul_nonneg (hμ _) (hν _)

theorem joint_mass (μ : I → ℝ) (ν : H → ℝ) (hn : ∑ j, ν j = 1)
    (P : I → Prop) : mass (joint μ ν) (fun x => P x.1) = mass μ P := by
  rw [mass,Fintype.sum_prod_type,mass]
  simp only [joint,← Finset.sum_mul,← Finset.mul_sum,hn,mul_one]

/-- The scalar coordinates are arbitrary independent weights. The common
condition is needed only on rows in the first rich-direction set. -/
theorem on_table (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (p : Paint) (o h x : RatFunc k) (hh : h ≠ 0)
    (hx : x ∈ opSet w d) (xf : x ∈ sectionPlane o h)
    (f : V → Finset (RatFunc k)) (dir : V → RatFunc k)
    (dep : ∀ i, f i ⊆ opSet w d)
    (plane : ∀ i, ∀ y ∈ f i, y ∈ sectionPlane o h)
    (rays : ∀ i, ∀ y ∈ f i, runs x (dir i) y)
    (ν : H → ℝ) (hν : ∀ j, 0 ≤ ν j) (hn : ∑ j, ν j = 1)
    (C D : T.Rows (T.expand w d) × H → V → Prop)
    (common : ∀ j u, C j u → let c := p.val ∘ T.χ (T.expand w d) j.1;
                              c x = 1 ∧ ∀ v, ∀ y ∈ f v, c y = 1 → y = x)
    (cmark : ∀ j u, C j u → ∃ y ∈ f u, p.val (T.χ (T.expand w d) j.1 y) = 2)
    (dmark : ∀ j v, D j v → ∃ y ∈ f v, p.val (T.χ (T.expand w d) j.1 y) = 3) :
    RayHits (joint (T.W (T.expand w d)) ν) C D := by
  intro A
  have bd := selected T test size p o h x hh hx xf f dir dep plane rays A
  rw [← joint_mass _ ν hn] at bd
  refine le_trans ?_ bd
  apply mass_mono (joint_nn _ _ (T.W_nn _) hν)
  rintro j ⟨⟨u,hu,cu⟩,⟨v,hv,dv⟩⟩
  obtain ⟨a,ha,ca⟩ := cmark j u cu
  obtain ⟨b,hb,db⟩ := dmark j v dv
  refine ⟨(common j u cu).1,⟨a,Finset.mem_biUnion.mpr ⟨u,hu,ha⟩,ca⟩,
     ⟨b,Finset.mem_biUnion.mpr ⟨v,hv,hb⟩,db⟩,?_⟩
  intro z hz
  obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hz
  exact (common j u cu).2 l z hl

#print axioms lone_many
#print axioms selected
#print axioms on_table
end ConcreteF.RayCount
