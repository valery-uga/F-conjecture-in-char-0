import PoleStep
import StarsProfileLine

/-!
# Propagation of the color of a ray by a shared partner

The two constant colors need only be different. The moving points
may carry the inactive color. A four-color quartet is impossible.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.SecondChart
open RationalSections.LabelHeight RationalSections.Compactness
open RatFunc (C X)
noncomputable section
namespace ConcreteF.ManyPole.Ray

variable {k : Type*} [Field k] {χ : RatFunc k → Fin 4} {w c q s y y' z h : k} {d D : ℕ}

def free (χ : RatFunc k → Fin 4) (w : k) (D : ℕ) (c : k) :=
  ∀ R ∈ opSet w D, InPole c R → Varies R → χ R ≠ 2 ∧ χ R ≠ 3

theorem free.mono {B : ℕ} (h : free χ w B c) (le : D ≤ B) :
    free χ w D c := fun R u => h R (opSet_mono _ le u)

theorem at_chart {T : Table k} {m : Posn k} (p : Paint) (test : T.tests w d)
    (hm : small w d m⁻¹) {i : T.Active} (hi : 0 < T.wt i) :
    QuartetsOn (opSet w d) (p.val ∘ T.colors i ∘ m) := by
  let j := T.inject hm i
  have pos : 0 < Row.density T (T.expand w d) (fun _ => 1) j := by
    simpa only [Row.density,one_pow,mul_one,j,T.inject_wt] using hi
  have a := (Row.positive_reading T _ p test (Finset.Subset.refl _) j pos).2
  have eq : T.χ (T.expand w d) j = T.colors i ∘ m := by
    ext1 R
    rw [show j = _ from rfl,T.inject_color,inv_inv]
    rfl
  rwa [eq] at a

theorem step (rule : QuartetsOn (opSet w d) χ)
    (origin : free χ w D c) (target : free χ w D (c+offset q s))
    (le : D ≤ d) (mz : C z ∈ opSet w D) (my : C y ∈ opSet w D)
    (hz : χ (C z) = 3) (hy : χ (C y) = 2)
    (ok : 1-q*s ≠ 0) (nh : h ≠ 0) (nr : factor y z h s ≠ 0)
    (pt : point z c q h ∈ opSet w D)
    (aux : partner z c q s (factor y z h s) ∈ opSet w D) :
    χ (partner z c q s (factor y z h s)) = χ (point z c q h) := by
  obtain ⟨a,b⟩ := origin _ pt (point_in _ _ _ _) (point_varies nh)
  obtain ⟨u,v⟩ := target _ aux (partner_in _ _ _ ok) (partner_varies ok nr)
  rcases rule _ (opSet_mono _ le mz) _ (opSet_mono _ le my)
    _ (opSet_mono _ le pt) _ (opSet_mono _ le aux) _ (constant_ratio z c y nh ok)
    (by rw [hz,hy]; decide) (by rw [hz]; exact b.symm) (by rw [hy]; exact a.symm)
    with eq|eq|eq
  · exact False.elim (v (eq.trans hz))
  · exact False.elim (u (eq.trans hy))
  exact eq

theorem propagate (rule : QuartetsOn (opSet w d) χ)
    (origin : free χ w D c) (target : free χ w D (c+offset q s))
    (le : D ≤ d) (mz : C z ∈ opSet w D) (my : C y ∈ opSet w D) (my' : C y' ∈ opSet w D)
    (hz : χ (C z) = 3) (hy : χ (C y) = 2) (hy' : χ (C y') = 2)
    (ok : 1-q*s ≠ 0) (nh : h ≠ 0) (nh' : h+(y'-y)*s ≠ 0) (nr : factor y z h s ≠ 0)
    (pt : point z c q h ∈ opSet w D) (pt' : point z c q (h+(y'-y)*s) ∈ opSet w D)
    (aux : partner z c q s (factor y z h s) ∈ opSet w D) :
    χ (point z c q h) = χ (point z c q (h+(y'-y)*s)) := by
  have a := step rule origin target le mz my hz hy ok nh nr pt aux
  have b := step rule origin target le mz my' hz hy' ok nh' (by rwa [same]) pt'
    (by rwa [same])
  rw [same] at b
  exact a.symm.trans b

#print axioms propagate
#print axioms at_chart
end ConcreteF.ManyPole.Ray
