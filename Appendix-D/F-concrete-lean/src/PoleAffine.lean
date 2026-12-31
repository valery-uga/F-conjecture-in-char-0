import PoleTransport
import ChildBaseAffine
import ChartPlanes

/-!
# Affine maps of moving pole planes

The origin c is arbitrary. This lets the argument use the chart
where the quadratic mark is X, with the original plane at pole c.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.SecondChart (poleLabel InPole)
open RationalSections.Compactness
open RationalSections.LabelHeight (sub sub_comp sub_const sub_var)
noncomputable section
namespace ConcreteF.ManyPole

variable {k : Type*} [Field k]

def substitute (r : kˣ) (v : k) : Posn k := (sub r v).toEquiv

def change (m : Posn k) (r : kˣ) (v : k) : Posn k := m * substitute r v * m⁻¹

theorem at_label (m : Posn k) (r : kˣ) (v : k) (R : RatFunc k) :
    change m r v (m R) = m (sub r v R) := by
  rw [change,Equiv.Perm.mul_apply,show m⁻¹ (m R) = R from m.symm_apply_apply R,Equiv.Perm.mul_apply]
  rfl

theorem inverse (m : Posn k) (r : kˣ) (v : k) :
    (change m r v)⁻¹ = m * (baseShift (-v) * Child.base 0 r) * m⁻¹ := by
  have e : baseShift (-v) * Child.base 0 r = (substitute r v)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    ext1 R
    simp only [Equiv.Perm.mul_apply, Child.base_apply,baseShift_apply,sub_comp,
      mul_zero,mul_neg,mul_one,add_zero]
    exact sub_inverse r v R
  rw [e,change,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]

theorem back (m : Posn k) (v : k) :
    change m 1 (-v) = (change m 1 v)⁻¹ := by
  rw [inverse,Child.base_one,mul_one]
  rfl

theorem at_pole (r : kˣ) (v d : k) {R : RatFunc k} (h : InPole (r.val*d+v) R) :
    InPole d (sub r v R) := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨a,b/r.val,?_⟩
  simp only [poleLabel,map_add,map_sub,map_div₀,sub_const,sub_var,map_mul]
  rw [show RatFunc.C r.val * RatFunc.X + RatFunc.C v -
      (RatFunc.C r.val * RatFunc.C d + RatFunc.C v) =
      RatFunc.C r.val * (RatFunc.X-RatFunc.C d) by ring,div_div]

theorem nonconstant (r : kˣ) (v : k) {R : RatFunc k} (h : ¬∃ a, R = RatFunc.C a) :
    ¬∃ a, sub r v R = RatFunc.C a := by
  rintro ⟨a,ha⟩
  exact h ⟨a,(sub r v).injective (ha.trans (sub_const r v a).symm)⟩

variable {T : Table k} {m : Posn k} {r : kˣ} {w v c d e : k} {b D : ℕ} {p : Paint}

def clear (T : Table k) (m : Posn k) (p : Paint) (w : k) (D : ℕ) (c : k)
    (x : T.Point) :=
  ∀ R ∈ opSet w D, InPole c R → (¬∃ a, R = RatFunc.C a) →
    p.val (T.read x (m R)) ≠ 2 ∧ p.val (T.read x (m R)) ≠ 3

theorem clear_mono {d' : ℕ} (le : D ≤ d') {x : T.Point} (h : clear T m p w d' c x) :
    clear T m p w D c x := fun R hr => h R (opSet_mono _ le hr)

theorem advance (sr : RatFunc.C r.val ∈ opSet w b) (sv : RatFunc.C v ∈ opSet w b)
    (send : r.val*d+v = e) {x : T.Point} (h : clear T m p w (b+D+2) d x) :
    clear T m p w D e (T.act (change m r v)⁻¹ x) := by
  intro R sh pol nc
  rw [T.read_pull,at_label]
  subst e
  exact h _ (sub_mem sr sv sh) (at_pole r v d pol) (nonconstant r v nc)

#print axioms advance
#print axioms inverse
end ConcreteF.ManyPole
