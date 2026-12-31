import FRBase

/-!
# The second partner of a Hesse triangle over a finite ring

The ordered triangle has colors 1, 2, 3 at x, y, z. Its second partner t
lies on xz and has the inactive color. Only the first line xy has the
two lower bounds. The projective draw will be used in the order x,z,y.
-/
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

variable {R : Type*} [CommRing R] [Fintype R]

def lastCase (χ : Coloring R) (x y z t : Pt R) (θ η : ℝ) : Prop :=
  χ x = 1 ∧ χ y = 2 ∧ χ z = 3 ∧ χ t = 0 ∧
  θ ≤ share χ x (y-x) 2 ∧ θ ≤ share χ x (y-x) 0 ∧ η ≤ area χ 3

namespace Last

/-- A primitive vector can be completed by a coordinate vector. -/
def complement (u : Pt R) : Pt R :=
  if IsUnit u.1 then (0,1) else (1,0)

theorem complement_basis {u : Pt R} (hu : prim u) : basis u (complement u) := by
  by_cases h : IsUnit u.1
  · simp [basis, complement, h, det2]
  · simpa [basis, complement, h, det2] using (hu.resolve_left h).neg

omit [Fintype R] in
theorem swapped {u v : Pt R} (huv : basis u v) : IsUnit (det2 v u) := by
  rw [show det2 v u = -det2 u v by unfold det2; ring]
  exact IsUnit.neg huv

omit [Fintype R] in
theorem adjugate (u v p : Pt R) :
    det2 v u • p = det2 p u • v + det2 v p • u := by
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, det2] <;> ring

/-- The coefficients are (i,ρ), so the point z has displacement ρ(v+i u).
Even when the ring has zero divisors, both inversions use units on the
restricted determinant domain. -/
def parameters (x u v z : Pt R) : Pt R :=
  let p := z-x
  let a := Ring.inverse (det2 v u) * det2 v p
  let b := Ring.inverse (det2 v u) * det2 p u
  (Ring.inverse b * a,b)

omit [Fintype R] in
theorem parameters_spec {x u v z : Pt R} (huv : basis u v) (hz : basis (z-x) u) :
    let q := parameters x u v z
    IsUnit q.2 ∧ x + q.2 • (v + q.1 • u) = z := by
  let p := z-x
  let d := det2 v u
  let a := Ring.inverse d * det2 v p
  let b := Ring.inverse d * det2 p u
  have hd : IsUnit d := swapped huv
  have hb : IsUnit b := hd.ringInverse.mul hz
  change IsUnit b ∧ x + b • (v + (Ring.inverse b * a) • u) = z
  refine ⟨hb,?_⟩
  have hp : b • v + a • u = p := by
    unfold b a
    rw [mul_smul, mul_smul, ← smul_add, ← adjugate, ← mul_smul]
    rw [show Ring.inverse d * det2 v u = 1 from Ring.inverse_mul_cancel _ hd, one_smul]
  rw [smul_add, ← mul_smul b, ← mul_assoc, Ring.mul_inverse_cancel _ hb, one_mul,
    hp, show p = z-x from rfl, add_sub_cancel]

omit [Fintype R] in
theorem parameters_injective {u v : Pt R} (huv : basis u v) (x : Pt R) :
    Set.InjOn (parameters x u v) {z : Pt R | basis (z-x) u} := by
  intro z hz z' hz' heq
  have hz1 := (parameters_spec (x:=x) (z:=z) huv hz).2
  have hz2 := (parameters_spec (x:=x) (z:=z') huv hz').2
  rw [heq] at hz1
  exact hz1.symm.trans hz2

theorem share_scale (χ : Coloring R) (x v : Pt R) (c : Fin 4) {r : R} (hr : IsUnit r) :
    share χ x (r • v) c = share χ x v c := by
  apply Fintype.expect_equiv (Units.mulRight hr.unit)
  intro a
  change flag (χ (x + a • r • v) = c) = flag (χ (x + (a * r) • v) = c)
  rw [mul_smul]

#print axioms parameters_spec
#print axioms share_scale

end Last
end ConcreteF.Final
