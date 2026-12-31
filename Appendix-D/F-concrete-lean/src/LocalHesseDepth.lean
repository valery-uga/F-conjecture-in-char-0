import LocalHesseJoint

/-!
# First residues and unit tests at a second depth

The matrices used for the odd test and the period test can live in
different quotients of the same local ring. Transfer only needs them
to agree after projection to the first residue field. Neither depth
must be larger than the other.
-/
open scoped Classical Matrix BigOperators
open RationalSections.Rooted
noncomputable section
namespace ConcreteF.Final

namespace QuotientLift

variable {O K R R' B : Type*} [CommRing O] [Field K] [CommRing R] [CommRing R']
    [CommRing B]

/-- Two lifts for a single place with a common projection on integral
elements. Units in the second ring are detected in the first residue. -/
structure DepthLink (L : QuotientLift O K R) (L' : QuotientLift O K R')
    (π : R →+* B) (π' : R' →+* B) : Prop where
  same : L.emb = L'.emb
  agree : ∀ a : O, π (L.red a) = π' (L'.red a)
  unit : ∀ a : R', IsUnit a ↔ π' a ≠ 0

variable {L : QuotientLift O K R} {L' : QuotientLift O K R'}
    {π : R →+* B} {π' : R' →+* B} {x x' : K} {y y' : R}

namespace DepthLink

theorem eq_first (d : DepthLink L L' π π') (e : L.Reduces x y)
    {r : R'} (e' : L'.Reduces x r) : π y = π' r := by
  obtain ⟨a,b,h,u,v⟩ := e
  obtain ⟨a',b',h',u',v'⟩ := e'
  rw [d.same] at u
  have eq : a*b' = a'*b := by
    apply L'.inj
    rw [map_mul,map_mul,← u,← u']
    ring
  apply ((h.map π).mul (h'.map π')).mul_left_cancel
  calc
    _ = π (L.red b * y) * π' (L'.red b') := by rw [map_mul]; ring
    _ = π' (L'.red (a*b')) := by rw [v,d.agree,map_mul,map_mul]
    _ = π' (L'.red b' * r) * π (L.red b) := by rw [eq,v',d.agree,map_mul,map_mul]
    _ = _ := by rw [map_mul]; ring

variable [Nontrivial B]

theorem transfer (d : DepthLink L L' π π') (e : L.Reduces x y) :
    L'.Reduces x (L'.residue x) := by
  obtain ⟨a,b,h,u,_⟩ := e
  have unit : IsUnit (L'.red b) := (d.unit _).mpr (by
    rw [← d.agree]
    exact (h.map π).ne_zero)
  have e' : L'.Reduces x (Ring.inverse (L'.red b) * L'.red a) := by
    refine ⟨a,b,unit,?_,?_⟩
    · rwa [← d.same]
    rw [← mul_assoc,Ring.mul_inverse_cancel _ unit,one_mul]
  rwa [e'.residue_eq]

theorem first_eq (d : DepthLink L L' π π') (e : L.Reduces x y) :
    L.firstResidue π x = L'.firstResidue π' x := by
  rw [e.firstResidue_eq]
  exact d.eq_first e (d.transfer e)

theorem unit_transfer (d : DepthLink L L' π π') (e : L.Reduces x y) (hy : IsUnit y) :
    IsUnit (L'.residue x) := by
  rw [d.unit, ← d.eq_first e (d.transfer e)]
  exact (hy.map π).ne_zero

theorem unit_sub_transfer (d : DepthLink L L' π π')
    (e : L.Reduces x y) (e' : L.Reduces x' y') (hy : IsUnit (y-y')) :
    IsUnit (L'.residue x - L'.residue x') := by
  rw [d.unit,map_sub,← d.eq_first e (d.transfer e),← d.eq_first e' (d.transfer e'),← map_sub]
  exact (hy.map π).ne_zero

theorem unit_sub_one_transfer (d : DepthLink L L' π π')
    (e : L.Reduces x y) (hy : IsUnit (y-1)) :
    IsUnit (L'.residue x - 1) := by
  simpa only [L'.reduces_one.residue_eq] using d.unit_sub_transfer e L.reduces_one hy

theorem unit_sub_of_ne (d : DepthLink L L' π π')
    (e : L.Reduces x y) (e' : L.Reduces x' y')
    (hne : L.firstResidue π x ≠ L.firstResidue π x') :
    IsUnit (L'.residue x - L'.residue x') := by
  rw [d.unit,map_sub]
  rw [d.first_eq e,d.first_eq e'] at hne
  exact sub_ne_zero.mpr hne

end DepthLink
end QuotientLift

variable {O K V : Type*} [CommRing O] [Field K]
    {R R' Z : V → Type*} [∀ v, CommRing (R v)] [∀ v, CommRing (R' v)]
    [∀ v, CommRing (Z v)] [∀ v, Nontrivial (R v)] [∀ v, Nontrivial (Z v)]
    {G : QuotientLift O K (∀ v, R v)} {L : ∀ v, QuotientLift O K (R v)}
    {L' : ∀ v, QuotientLift O K (R' v)}
    {π : ∀ v, R v →+* Z v} {π' : ∀ v, R' v →+* Z v}
    {ζ : O}
    (same : ∀ v, (L v).emb = G.emb) (red : ∀ v x, (L v).red x = G.red x v)
    (link : ∀ v, (L v).DepthLink (L' v) (π v) (π' v))

include same red link

theorem globalPole_depth {m : ∀ v, Mat3 (R v)} {v : V}
    (hm : retained ((L v).red ζ) (m v)) (t : TripleIndex) :
    let c := globalPole G ζ t m
    (L' v).Reduces c ((L' v).residue c) ∧
      (L v).firstResidue (π v) c = (L' v).firstResidue (π' v) c ∧
      IsUnit ((L' v).residue c) ∧ IsUnit ((L' v).residue c - 1) := by
  have e := globalPole_reduces same red hm t
  have u := draw_pole_units hm t.property
  exact ⟨(link v).transfer e,(link v).first_eq e,
    (link v).unit_transfer e u.1,(link v).unit_sub_one_transfer e u.2⟩

theorem globalPole_depth_ne {m m' : ∀ v, Mat3 (R v)} {v : V}
    (hm : retained ((L v).red ζ) (m v)) (hm' : retained ((L v).red ζ) (m' v))
    (t t' : TripleIndex)
    (hne : (L v).firstResidue (π v) (globalPole G ζ t m) ≠
      (L v).firstResidue (π v) (globalPole G ζ t' m')) :
    IsUnit ((L' v).residue (globalPole G ζ t m) - (L' v).residue (globalPole G ζ t' m')) :=
  (link v).unit_sub_of_ne (globalPole_reduces same red hm t)
    (globalPole_reduces same red hm' t') hne

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (R v)]

/-- The test ring can be chosen independently of the matrix ring. -/
theorem cross_depth_pole_rate
    (hz : ∀ v, ((L v).red ζ)^2 + (L v).red ζ + 1 = 0)
    (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816)
    (v : V) (t : TripleIndex) (b : Z v) :
    prob (fun a : JointDraw (fun u => (L u).red ζ) =>
      (L' v).firstResidue (π' v) (globalPole G ζ t (fun u => (a u).val)) = b) ≤ 2/(2^816:ℝ) := by
  refine le_trans ?_ (global_pole_rate same red hz hr π v t b)
  apply prob_mono
  intro a eq
  exact (globalPole_depth same red link (m := fun u => (a u).val) (a v).property t).2.1.trans eq

#print axioms QuotientLift.DepthLink.transfer
#print axioms globalPole_depth
#print axioms globalPole_depth_ne
#print axioms cross_depth_pole_rate
end ConcreteF.Final
