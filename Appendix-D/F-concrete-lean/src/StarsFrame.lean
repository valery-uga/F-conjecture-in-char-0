import StarsProfileLine
import StarsScalars

/-!
# Coordinates and row bounds for the two finite stars

Use the same ratios for the two coordinates of every probe. The starting
rows can be extended by at most one row per marked point and an optional
zero row. Both scalar coordinates have an explicit expression depth.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Stars
noncomputable section
namespace ConcreteF.Row
variable {k H J : Type*} [Field k] {w : k} {b N : ℕ}

def starStep (x y : k) (a : Fin N × Fin N) :=
  x + (factor k a.2 / factor k a.1) * (y-x)

def starRows (x y z : k) (N : ℕ) : Finset k :=
  insert x (((Finset.univ : Finset (Fin N × Fin N)).image (starStep x y)) ∪
    ((Finset.univ : Finset (Fin N × Fin N)).image (starStep x z)))

theorem starRows_card (x y z : k) (N : ℕ) :
    (starRows x y z N).card ≤ 2*N^2+1 := by
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_)
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,sq,two_mul]

theorem starStep_depth {x y : k} (hx : RatFunc.C x ∈ opSet w b)
    (hy : RatFunc.C y ∈ opSet w b) (a : Fin N × Fin N) :
    RatFunc.C (starStep x y a) ∈ opSet w (b+N+3) := by
  rw [starStep,map_add,map_mul,map_div₀,map_sub]
  refine opSet_add (opSet_mono _ (by omega) hx) (opSet_mul ?_ ?_)
  · exact opSet_mono _ (by omega) (opSet_div (factor_depth w a.2) (factor_depth w a.1))
  · exact opSet_mono _ (by omega) (opSet_sub hy hx)

theorem starRows_depth {x y z : k} (hx : RatFunc.C x ∈ opSet w b)
    (hy : RatFunc.C y ∈ opSet w b) (hz : RatFunc.C z ∈ opSet w b)
    {u : k} (hu : u ∈ starRows x y z N) : RatFunc.C u ∈ opSet w (b+N+3) := by
  rcases Finset.mem_insert.mp hu with rfl|ha
  · exact opSet_mono _ (by omega) hx
  rcases Finset.mem_union.mp ha with ha|ha
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    exact starStep_depth hx hy _
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    exact starStep_depth hx hz _

theorem starStep_point (o v h : RatFunc k) (x y t s : k) (a : Fin N × Fin N) :
    basePoint o v h (starStep x y a) (starStep t s a) =
      scaled (basePoint o v h x t) (basePoint o v h y s) a.1 a.2 := by
  simp only [basePoint,starStep,scaled,ray,map_add,map_sub,map_mul]
  ring

theorem mark_coordinates (o v h : RatFunc k) (x y z t u s : k) (N : ℕ)
    {m : RatFunc k} (hm : m ∈ marks (basePoint o v h x t)
      (basePoint o v h y u) (basePoint o v h z s) N) :
    ∃ a ∈ starRows x y z N, ∃ l ∈ starRows t u s N, basePoint o v h a l = m := by
  rcases Finset.mem_insert.mp hm with rfl|ha
  · exact ⟨x,Finset.mem_insert_self _ _, t,Finset.mem_insert_self _ _,rfl⟩
  rcases Finset.mem_union.mp ha with ha|ha
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨starStep x y a,Finset.mem_insert_of_mem (Finset.mem_union.mpr
      (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ a)))),
      starStep t u a,Finset.mem_insert_of_mem (Finset.mem_union.mpr
      (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ a)))),
      starStep_point o v h x y t u a⟩
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨starStep x z a,Finset.mem_insert_of_mem (Finset.mem_union.mpr
      (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ a)))),
      starStep t s a,Finset.mem_insert_of_mem (Finset.mem_union.mpr
      (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ a)))),
      starStep_point o v h x z t s a⟩

theorem transverse_base (o v h : RatFunc k) (iv : ∀ c : k, v ≠ RatFunc.C c*h)
    {x y : k} (ne : x ≠ y) (u t : k) :
    ¬runs (basePoint o v h x u) h (basePoint o v h y t) := by
  rintro ⟨a,ha⟩
  unfold basePoint at ha
  have e : RatFunc.C (y-x) * v = RatFunc.C (a+u-t) * h := by
    rw [map_sub,map_sub,map_add]
    linear_combination ha
  have nz : RatFunc.C (y-x) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr ne.symm)
  refine iv ((a+u-t)/(y-x)) ?_
  apply mul_left_cancel₀ nz
  rw [e,map_div₀,← mul_assoc,mul_div_cancel₀ _ nz]

theorem base_in_frame (o : RatFunc k) {v h r₀ : RatFunc k}
    (hv : v ∈ sectionPlane 0 r₀) (hh : h ∈ sectionPlane 0 r₀) (x t : k) :
    basePoint o v h x t ∈ sectionPlane o r₀ := by
  obtain ⟨a,ha,rfl⟩ := hv
  obtain ⟨b,hb,rfl⟩ := hh
  exact ⟨_,(ha.scale x).add (hb.scale t),by unfold basePoint; ring⟩

variable [Fintype H]

/-- Enlarge any finite collection of rows, retaining the origin. -/
def enlargedRows (r : H → k) (x y z : k) (N : ℕ) : Finset k :=
  insert 0 ((Finset.univ.image r) ∪ starRows x y z N)

theorem enlarged_card (r : H → k) (x y z : k) (N : ℕ) :
    (enlargedRows r x y z N).card ≤ Fintype.card H + (2*N^2+1) + 1 := by
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  rw [← Finset.card_univ]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (starRows_card _ _ _ _))

theorem enlarged_orig (r : H → k) (x y z : k) (N : ℕ) (i : H) :
    r i ∈ enlargedRows r x y z N :=
  Finset.mem_insert_of_mem (Finset.mem_union.mpr
    (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

theorem enlarged_probe (r : H → k) {x y z u : k} (hu : u ∈ starRows x y z N) :
    u ∈ enlargedRows r x y z N :=
  Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inr hu))

theorem enlarged_depth {r : H → k} {x y z : k} (hr : ∀ i, RatFunc.C (r i) ∈ opSet w b)
    (hx : RatFunc.C x ∈ opSet w b) (hy : RatFunc.C y ∈ opSet w b)
    (hz : RatFunc.C z ∈ opSet w b) {u : k} (hu : u ∈ enlargedRows r x y z N) :
    RatFunc.C u ∈ opSet w (b+N+3) := by
  rcases Finset.mem_insert.mp hu with rfl|hh
  · rw [map_zero]
    exact opSet_zero _ _
  rcases Finset.mem_union.mp hh with hh|hh
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    exact opSet_mono _ (by omega) (hr i)
  exact starRows_depth hx hy hz hh

#print axioms mark_coordinates
#print axioms transverse_base
#print axioms enlarged_depth
end ConcreteF.Row
