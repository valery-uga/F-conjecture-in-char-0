import ConfineEnergySides

/-!
# Supplying the two exclusions from a bounded line condition

The name of the line is independent of both chosen points. An
off-line restriction inside one common finite frame suffices.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.Confine

variable {k : Type*} [Field k] {T : Table k} {w r : k} {d e : ℕ}
  {x y z o v b l : RatFunc k} {i : T.Active} {p : Paint}

theorem off_line (out : ¬runs o v x) (line : runs o v y) (nz : r ≠ 0) :
    ¬runs o v (y+RatFunc.C r*(x-y)) := by
  obtain ⟨s,hs⟩ := line
  rintro ⟨t,ht⟩
  apply out
  refine ⟨s+(t-s)/r,?_⟩
  have ne : RatFunc.C r ≠ 0 := (map_ne_zero _).mpr nz
  rw [map_add,map_div₀,map_sub]
  rw [hs] at ht
  field_simp
  linear_combination ht

theorem label_bound (hx : x ∈ opSet w e) (hy : y ∈ opSet w e)
    (hr : RatFunc.C r ∈ opSet w (e+2)) :
    y+RatFunc.C r*(x-y) ∈ opSet w (e+4) :=
  opSet_add (opSet_mono w (by omega) hy) (opSet_mul hr
    (opSet_mono w (by omega) (opSet_sub hx hy)))

theorem named_of_line (out : ¬runs o v x) (ly : runs o v y) (lz : runs o v z)
    (px : x ∈ sectionPlane b l) (py : y ∈ sectionPlane b l) (pz : z ∈ sectionPlane b l)
    (hx : x ∈ opSet w e) (hy : y ∈ opSet w e) (hz : z ∈ opSet w e) (lim : e+4 ≤ d)
    (cx : p.val (T.colors i x) = 1) (cy : p.val (T.colors i y) = 2)
    (cz : p.val (T.colors i z) = 3)
    (line : ∀ a ∈ opSet w d, a ∈ sectionPlane b l →
      (p.val (T.colors i a) = 2 ∨ p.val (T.colors i a) = 3) → runs o v a) :
    named T w e p x y z i := by
  refine ⟨cx,cy,cz,fun r nr mr => ⟨?_,?_⟩⟩
  · intro eq
    exact off_line out ly nr (line _ (opSet_mono _ lim (label_bound hx hy mr))
      (includes_run py px ⟨r,rfl⟩) (.inl eq))
  · intro eq
    exact off_line out lz nr (line _ (opSet_mono _ lim (label_bound hx hz mr))
      (includes_run pz px ⟨r,rfl⟩) (.inr eq))

#print axioms named_of_line
#print axioms subevent_sides
end ConcreteF.Confine
