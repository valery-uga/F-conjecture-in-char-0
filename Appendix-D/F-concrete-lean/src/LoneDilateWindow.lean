import LoneDilateAverage
import StarsLone

/-!
# The two-ray test inside the enlarged table

All inverse images of the two colored endpoints enter one fixed list.
Every translated list lies on the same rays and inside the prescribed
operation depth. The color test is supported on the enlarged table.
-/
open scoped Classical
open ExplicitCurve (E)
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
noncomputable section
namespace ConcreteF.TwoCenter.Star

variable {k : Type*} [Field k] {x y z b l : RatFunc k} {w : k} {u d : ℕ}
    {F : Finset (Posn k)}

def sample (F : Finset (Posn k)) (y z : RatFunc k) :=
  (F.image fun g => g⁻¹ y) ∪ (F.image fun g => g⁻¹ z)

theorem centered.runs {g : Posn k} (hg : centered x g) (y : RatFunc k) :
    runs x (y-x) (g y) := by
  obtain ⟨r,rfl⟩ := hg
  exact ⟨r,dilation_apply x r y⟩

theorem sample_rays (hF : ∀ g ∈ F, centered x g) :
    (sample F y z : Set _) ⊆ onRays x {y-x,z-x} := by
  intro t ht
  rcases Finset.mem_union.mp ht with h|h
  · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
    exact ⟨y-x,Finset.mem_insert_self ..,(hF g hg).inv.runs _⟩
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
  exact ⟨z-x,by simp,(hF g hg).inv.runs _⟩

theorem sample_plane (hF : ∀ g ∈ F, centered x g)
    (hl : l ≠ 0) (px : x ∈ sectionPlane b l)
    (py : y ∈ sectionPlane b l) (pz : z ∈ sectionPlane b l) :
    inPlane (fun t : ↥(insert x (sample F y z)) => t.val) := by
  refine ⟨b,l,hl,?_⟩
  rintro ⟨t,ht⟩
  change t ∈ sectionPlane b l
  rcases Finset.mem_insert.mp ht with rfl|h
  · exact px
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
    exact includes_run px py ((hF g hg).inv.runs _)
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
  exact includes_run px pz ((hF g hg).inv.runs _)

theorem sample_depth (hF : ∀ g ∈ F, small w (cost u) g)
    (hy : y ∈ opSet w u) (hz : z ∈ opSet w u) :
    sample F y z ⊆ opSet w (cost u + cost u + u + 12) := by
  intro t ht
  rcases Finset.mem_union.mp ht with h|h
  · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
    exact (hF g hg).inv_act hy
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
  exact (hF g hg).inv_act hz

theorem centered.preserves {g : Posn k} (hg : centered x g)
    {t : RatFunc k} {D : Finset (RatFunc k)} (ht : t ∈ onRays x D) :
    g t ∈ onRays x D := by
  obtain ⟨r,rfl⟩ := hg
  obtain ⟨v,hv,s,rfl⟩ := ht
  refine ⟨v,hv,r*s,?_⟩
  rw [dilation_apply,map_mul]
  ring

def window (T : Table k) (U : Finset (Posn k)) (a : RatFunc k)
    (s : Finset (RatFunc k)) (p : Paint) (i : T.Point) :=
  flag (i.1 ∈ U ∧ Stars.lone a s (p.val ∘ T.read i))

variable (T : Table k)

theorem window_finite (U : Finset (Posn k)) (p : Paint)
    (a : RatFunc k) (s : Finset (RatFunc k)) :
    FiniteVec T (window T U a s p) :=
  finiteVec_of_rows T U _ fun _ hi => flag_false (fun h => hi h.1)

theorem window_mass (U : Finset (Posn k)) (p : Paint)
    (a : RatFunc k) (s : Finset (RatFunc k)) :
    sqNorm T (window T U a s p) =
      mass (T.W U) (fun i => Stars.lone a s (p.val ∘ T.χ U i)) := by
  rw [sqNorm_rows T U (window T U a s p) (fun _ hi => flag_false (fun h => hi h.1))]
  apply Finset.sum_congr rfl
  intro j _
  have eq : window T U a s p (j.1.val,j.2) =
      flag (Stars.lone a s (p.val ∘ T.χ U j)) :=
    congrArg flag (propext (and_iff_right j.1.property))
  change T.W U j * window T U a s p (j.1.val,j.2)^2 =
    T.W U j * flag (Stars.lone a s (p.val ∘ T.χ U j))
  rw [eq]
  by_cases h : Stars.lone a s (p.val ∘ T.χ U j) <;> simp [h]

theorem window_bound (hu : 100 ≤ u) (hd : E u ≤ d)
    (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (p : Paint) (hl : l ≠ 0) (px : x ∈ sectionPlane b l)
    (py : y ∈ sectionPlane b l) (pz : z ∈ sectionPlane b l)
    (hx : x ∈ opSet w u) (hy : y ∈ opSet w u) (hz : z ∈ opSet w u)
    (hF : ∀ g ∈ F, centered x g ∧ small w (cost u) g) :
    sqNorm T (window T (T.expand w d) x (sample F y z) p) ≤ 2 := by
  have budget := room hu
  have inc : insert x (sample F y z) ⊆ opSet w d :=
    Finset.insert_subset (opSet_mono _ (by omega) hx)
      ((sample_depth (fun g hg => (hF g hg).2) hy hz).trans (opSet_mono _ (by omega)))
  have hc : ∀ g ∈ F, centered x g := fun g hg => (hF g hg).1
  rw [window_mass,← mul_one (2:ℝ)]
  exact T.expanded_le _ (fun c => Stars.lone x (sample F y z) (p.val ∘ c))
    zero_le_one size fun g hg => Stars.lone_bound (y := y) (z := z) (h g hg)
      T.nn p inc (sample_plane hc hl px py pz) (sample_rays hc)

theorem window_hits (hu : 100 ≤ u) (hd : E u ≤ d)
    (p : Paint) (hy : y ∈ opSet w u) (hz : z ∈ opSet w u)
    (hF : ∀ g ∈ F, centered x g ∧ small w (cost u) g)
    (i : T.Active) (cx : p.val (T.colors i x) = 1)
    (cy : p.val (T.colors i y) = 2) (cz : p.val (T.colors i z) = 3)
    (alone : ∀ r ∈ opSet w (E u), r ∈ onRays x {y-x,z-x} → p.val (T.colors i r) = 1 → r = x)
    {g : Posn k} (hg : g ∈ F) :
    window T (T.expand w d) x (sample F y z) p (T.act g⁻¹ (i.1.val,i.2)) = 1 := by
  have budget := room hu
  obtain ⟨fix,sm⟩ := hF g hg
  have read (t : RatFunc k) :
      (p.val ∘ T.read (T.act g⁻¹ (i.1.val,i.2))) t = p.val (T.colors i (g t)) :=
    congrArg p.val (T.read_pull g _ _)
  apply flag_true
  refine ⟨Finset.mem_image₂.mpr ⟨g⁻¹,mem_pool.mpr (sm.inv.mono (by omega)),_,i.1.property,rfl⟩,
    ?_,⟨g⁻¹ y,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg),?_⟩,
    ⟨g⁻¹ z,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg),?_⟩,?_⟩
  · rw [read,fix.fix,cx]
  · rw [read,show g (g⁻¹ y) = y from g.apply_symm_apply y,cy]
  · rw [read,show g (g⁻¹ z) = z from g.apply_symm_apply z,cz]
  intro t ht ct
  rw [read] at ct
  have depth : g t ∈ opSet w (E u) :=
    opSet_mono _ (by omega) (sm.act (sample_depth (fun a ha => (hF a ha).2) hy hz ht))
  have ray : t ∈ onRays x {y-x,z-x} :=
    sample_rays (fun a ha => (hF a ha).1) ht
  exact g.injective ((alone _ depth (fix.preserves ray) ct).trans fix.fix.symm)

#print axioms window_bound
#print axioms window_hits
end ConcreteF.TwoCenter.Star
