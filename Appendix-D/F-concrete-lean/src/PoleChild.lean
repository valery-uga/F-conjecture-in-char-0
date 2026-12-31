import PoleCoordinates
import SupportWindow
import ChildMarkers

/-!
# What remains if the fourth color is correct but the child fails

The second copy of each endpoint becomes a constant in the normalized
chart. It gives an exit for the appropriate nonconstant side. Failure
of a weak certificate therefore gives the base witness event. Confinement
in the original chart gives the large negative pole test.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.Windows ConcreteF.Physical
open ConcreteF.SecondChart
open RatFunc (C X)
noncomputable section
namespace ConcreteF.ManyPole.Ray
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {x y z r : Pt Ground} {T : Table Ground} {i : T.Active} {n D d B : ℕ}
variable {p : Paint} {s : Pt Ground × Pt Ground × Pt Ground}

theorem constant_exit {χ : RatFunc Ground → Fin 4} {v w : Ground}
    (mv : C v ∈ opSet omegaK D) (nv : C v ≠ C w) (eq : χ (C v) = χ (C w)) :
    Exit (plane D) χ (C w) X := by
  have z : C (0:Ground) ∈ opSet omegaK D := by rw [map_zero]; exact opSet_zero _ _
  refine ⟨C v,Finset.mem_image.mpr ⟨(0,v),(mem_points _).mpr ⟨z,mv⟩,
    by simp [sec,lin]⟩,.inl eq,?_⟩
  rintro ⟨a,e⟩
  have h := congrArg (sub (1:Groundˣ) (1:Ground)) e
  simp only [map_add,map_mul,map_sub,sub_const,sub_var,Units.val_one,map_one,one_mul] at h
  have u : C a = 0 := by linear_combination e - h
  rw [u,zero_mul,add_zero] at e
  exact nv e

theorem exits (a : Good x y z) (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    (extra : Support.Extra n x y z (T.colors i) s) (le : n+2 ≤ D) :
    Exit (plane D) (T.colors i ∘ gT a) 0 X ∧ Exit (plane D) (T.colors i ∘ gT a) 1 X := by
  have left := other_constant a extra.left
  have right := other_constant a extra.right
  have m1 := opSet_mono _ le (ratio_mem ((mem_points _).mp extra.my) hy hz)
  have m2 := opSet_mono _ le (ratio_mem ((mem_points _).mp extra.mz) hy hz)
  constructor
  · rw [← map_zero (C : Ground →+* RatFunc Ground)]
    apply constant_exit m1
    · intro h
      exact extra.ny (left.symm.trans (by rw [h,map_zero,gT_zero]))
    · simpa only [Function.comp_apply,left,map_zero,gT_zero] using extra.cy
  · rw [← map_one (C : Ground →+* RatFunc Ground)]
    apply constant_exit m2
    · intro h
      exact extra.nz (right.symm.trans (by rw [h,map_one,gT_one]))
    · simpa only [Function.comp_apply,right,map_one,gT_one] using extra.cz

theorem child_event (a : Good x y z) (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    (extra : Support.Extra n x y z (T.colors i) s)
    (col : Support.colors x y z (T.colors i) p) (ord : Ordered (T.colors i) x y z)
    (le : n+2 ≤ D) (price : d ≤ D) (fail : ¬Weak (plane D) (T.colors i ∘ gT a)) :
    Child.Witness.event T (gT a) d p i := by
  obtain ⟨e,f⟩ := exits a hy hz extra le
  have no : ¬Child.off (T.colors i ∘ gT a) D := by
    intro o
    obtain ⟨z,o',x⟩ := Child.X_points D
    exact fail ⟨0,1,X,z,o',x,ord.normalized,Child.off_exit o,e,f⟩
  have h0 : p.val ((T.colors i ∘ gT a) 0) = 2 := by simpa only [Function.comp_apply,gT_zero] using col.2.1
  have h1 : p.val ((T.colors i ∘ gT a) 1) = 3 := by simpa only [Function.comp_apply,gT_one] using col.2.2
  refine ⟨by rw [gT_X,ord.2.2,col.1],h0,h1,?_⟩
  intro R m nc
  exact Child.unpaint h0 h1 no R (plane_mono price m) nc

theorem original_free (a : Good x y z) (hx : Bdd omegaK n x)
    (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    (col : Support.colors x y z (T.colors i) p)
    (side : Support.confined B y z (T.colors i)) (price : n+D+9 ≤ B) :
    free (name T (gT a) p i) omegaK D (pole x y z) := by
  intro R mem pol nc
  have excluded : ¬(T.colors i (gT a R) = T.colors i (sec y) ∨
      T.colors i (gT a R) = T.colors i (sec z)) :=
    fun c => nc ((gT_runs a R).mp (side _ (opSet_mono _ price (gT_mem a hx hy hz mem))
      ((gT_isSection a R).mpr pol) c))
  exact ⟨fun h => excluded (.inl (p.val.injective (h.trans col.2.1.symm))),
    fun h => excluded (.inr (p.val.injective (h.trans col.2.2.symm)))⟩

#print axioms child_event
#print axioms original_free
end ConcreteF.ManyPole.Ray
