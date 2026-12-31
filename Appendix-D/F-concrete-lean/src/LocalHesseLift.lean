import LocalEightLift
import LocalHesseDraw

/-!
# Reduction for projective Hesse placements

A projective point lifted over a ring O can have a nonintegral affine
coordinate in the coefficient field. It has a well-defined reduction
whenever a denominator has invertible image in the finite quotient R.
No embedding of the number field into the finite ring is assumed.
-/
open scoped Classical Matrix
open RationalSections.Rooted RationalSections.LabelHeight
noncomputable section
namespace ConcreteF.Final

variable {O K R : Type*} [CommRing O] [Field K] [CommRing R]

namespace QuotientLift
variable {L : QuotientLift O K R} {x x' : K} {y y' : R}

/-- Reducing a fraction with a denominator invertible in the quotient. -/
def Reduces (L : QuotientLift O K R) (x : K) (y : R) : Prop :=
  ∃ a b : O, IsUnit (L.red b) ∧ L.emb b * x = L.emb a ∧ L.red b * y = L.red a

theorem reduces_emb (L : QuotientLift O K R) (a : O) : L.Reduces (L.emb a) (L.red a) :=
  ⟨a, 1, by simp, by simp, by simp⟩

theorem reduces_lift (L : QuotientLift O K R) (a : R) : L.Reduces (L.emb (L.lift a)) a :=
  by simpa only [L.sec] using L.reduces_emb (L.lift a)

theorem reduces_zero (L : QuotientLift O K R) : L.Reduces 0 0 := by
  simpa using L.reduces_emb 0

theorem reduces_one (L : QuotientLift O K R) : L.Reduces 1 1 := by
  simpa using L.reduces_emb 1

theorem Reduces.neg (e : L.Reduces x y) : L.Reduces (-x) (-y) := by
  obtain ⟨a,b,h,u,v⟩ := e
  exact ⟨-a,b,h,by rw [map_neg,mul_neg,u],by rw [map_neg,mul_neg,v]⟩

theorem Reduces.add (e : L.Reduces x y) (e' : L.Reduces x' y') :
    L.Reduces (x+x') (y+y') := by
  obtain ⟨a,b,h,u,v⟩ := e
  obtain ⟨a',b',h',u',v'⟩ := e'
  refine ⟨a*b' + a'*b, b*b', by rw [map_mul]; exact h.mul h', ?_, ?_⟩
  · simp only [map_add,map_mul,← u,← u']
    ring
  simp only [map_add,map_mul,← v,← v']
  ring

theorem Reduces.sub (e : L.Reduces x y) (e' : L.Reduces x' y') :
    L.Reduces (x-x') (y-y') := by
  simpa only [sub_eq_add_neg] using e.add e'.neg

theorem Reduces.mul (e : L.Reduces x y) (e' : L.Reduces x' y') :
    L.Reduces (x*x') (y*y') := by
  obtain ⟨a,b,h,u,v⟩ := e
  obtain ⟨a',b',h',u',v'⟩ := e'
  exact ⟨a*a', b*b', by rw [map_mul]; exact h.mul h',
    by rw [map_mul,map_mul,← u,← u']; ring,
    by rw [map_mul,map_mul,← v,← v']; ring⟩

theorem Reduces.unique (e : L.Reduces x y) (e' : L.Reduces x y') : y = y' := by
  obtain ⟨a,b,h,u,v⟩ := e
  obtain ⟨a',b',h',u',v'⟩ := e'
  have eq : a*b' = a'*b := by
    apply L.inj
    rw [map_mul,map_mul,← u,← u']
    ring
  apply (h.mul h').mul_left_cancel
  calc
    _ = L.red b * y * L.red b' := by ring
    _ = L.red b' * y' * L.red b := by rw [v,v',← map_mul,← map_mul,eq]
    _ = _ := by ring

theorem Reduces.eq_zero (e : L.Reduces x y) (hx : x = 0) : y = 0 :=
  e.unique (hx.symm ▸ L.reduces_zero)

theorem Reduces.ne_zero (e : L.Reduces x y) (hy : y ≠ 0) : x ≠ 0 :=
  fun hx => hy (e.eq_zero hx)

variable [Nontrivial R]

theorem Reduces.inv (e : L.Reduces x y) (hy : IsUnit y) :
    L.Reduces (x⁻¹) (Ring.inverse y) := by
  have hx := e.ne_zero hy.ne_zero
  obtain ⟨a,b,h,u,v⟩ := e
  exact ⟨b,a,by rw [← v]; exact h.mul hy,
    by rw [← u,mul_assoc,mul_inv_cancel₀ hx,mul_one],
    by rw [← v,mul_assoc,Ring.mul_inverse_cancel y hy,mul_one]⟩

theorem Reduces.div (e : L.Reduces x y) (e' : L.Reduces x' y') (h : IsUnit y') :
    L.Reduces (x/x') (y*Ring.inverse y') := by
  rw [div_eq_mul_inv]
  exact e.mul (e'.inv h)

theorem Reduces.unit (e : L.Reduces x y) (h : IsUnit y) : IsUnit x :=
  isUnit_iff_ne_zero.mpr (e.ne_zero h.ne_zero)

end QuotientLift

theorem map_hcol (f : O →+* R) (z : O) (i : Hesse) :
    f ∘ hcol z i = hcol (f z) i := by
  ext j
  fin_cases j <;> simp [hcol,evalPair]

theorem map_hcol_mul (f : O →+* R) (z : O) (M : Mat3 O) (i : Hesse) (j : Fin 3) :
    f ((M *ᵥ hcol z i) j) = (f.mapMatrix M *ᵥ hcol (f z) i) j := by
  rw [f.map_mulVec, map_hcol]
  rfl

namespace QuotientLift
variable {L : QuotientLift O K R} {z : O} {M : Mat3 O}

/-- Both affine coordinates have the specified reductions. -/
def ReducesPt (L : QuotientLift O K R) (x : Pt K) (y : Pt R) : Prop :=
  L.Reduces x.1 y.1 ∧ L.Reduces x.2 y.2

theorem reduces_det (L : QuotientLift O K R) (M : Mat3 O) :
    L.Reduces (L.emb.mapMatrix M).det (L.red.mapMatrix M).det := by
  rw [← RingHom.map_det,← RingHom.map_det]
  exact L.reduces_emb _

theorem reduces_hcol_mul (L : QuotientLift O K R) (z : O) (M : Mat3 O)
    (i : Hesse) (j : Fin 3) : L.Reduces
      ((L.emb.mapMatrix M *ᵥ hcol (L.emb z) i) j)
      ((L.red.mapMatrix M *ᵥ hcol (L.red z) i) j) := by
  rw [← map_hcol_mul,← map_hcol_mul]
  exact L.reduces_emb _

variable [Nontrivial R]

theorem reduces_draw (h : retained (L.red z) (L.red.mapMatrix M)) (i : Hesse) :
    L.ReducesPt (drawPt (L.emb z) (L.emb.mapMatrix M) i)
      (drawPt (L.red z) (L.red.mapMatrix M) i) := by
  have den := (L.reduces_hcol_mul z M i 2).inv (h.2.1 i)
  rw [← Ring.inverse_eq_inv] at den
  exact ⟨den.mul (L.reduces_hcol_mul z M i 0), den.mul (L.reduces_hcol_mul z M i 1)⟩

theorem retained_of_reduction (h : retained (L.red z) (L.red.mapMatrix M)) :
    retained (L.emb z) (L.emb.mapMatrix M) := by
  refine ⟨(L.reduces_det M).unit h.1, fun i =>
    (L.reduces_hcol_mul z M i 2).unit (h.2.1 i), ?_⟩
  intro i j ne
  exact ((reduces_draw h j).1.sub (reduces_draw h i).1).unit (h.2.2 i j ne)

end QuotientLift

#print axioms QuotientLift.reduces_draw
#print axioms QuotientLift.retained_of_reduction
end ConcreteF.Final
