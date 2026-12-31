import StarReflect

/-! The two starred coordinates share one factorization and scaling rule. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.SecondChart
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def starChart (west : Bool) : Posn Ground :=
  if west then Horizontal.flip * timesX⁻¹ else timesX⁻¹

def poleDir (west : Bool) := if west then PoleWork.reflected else PoleWork.pole

def normalized (west : Bool) (a r : Groundˣ) (p q : Ground) :=
  if west then reflectTurn a r p q else turn a r p q

theorem star_small (w : Bool) : small omegaK 13 (starChart w) := by
  have h := (small_timesX omegaK 0).inv
  cases w
  · exact h.mono (by decide)
  simp only [starChart,if_true]
  have z := Motions.small.mul PoleWork.flip_small h
  exact z.mono (by decide)

theorem normalized_eq (w : Bool) (a r : Groundˣ) (p q c : Ground) :
    starChart w * motion a 0 (scalarUnit r) (poly p q c) * (starChart w)⁻¹ =
      Row.motion (poleDir w) c * normalized w a r p q := by
  cases w
  · simp only [starChart,Bool.false_eq_true,if_false,inv_inv]
    exact star_factor a r p q c
  exact reflection_factor a r p q c

variable {a r : Groundˣ} {p q : Ground} {v : AllPlaces Ground} {d : ℕ} {ε : ℝ}

theorem norm_scales (w : Bool) (hr : C r.val ∈ opSet omegaK d)
    (nr : placeNorm v (r.val-1) ≤ ε) (one : ε ≤ 1) :
    Scaled (Row.motion (poleDir w)) v d (normalized w a r p q) := by
  refine ⟨r.val,hr,(near_two _ nr one).trans (by norm_num),?_⟩
  cases w
  · exact turn_scales _ _ _ _
  exact reflection_scales _ _ _ _

theorem norm_window (w : Bool) (nr : placeNorm v (r.val-1) ≤ ε)
    (na : placeNorm v (a.val-1) ≤ ε) (np : placeNorm v p ≤ ε)
    (nq : placeNorm v q ≤ ε) (one : ε ≤ 1) :
    ChartMotion (placeNorm v) (5*ε) false false (normalized w a r p q) := by
  have nn := ((placeNorm v).nonneg _).trans np
  have le : ε ≤ 5*ε := by linarith
  have m := near_times _ nr na one
  have c : placeNorm v ((r*a).val-1) ≤ 5*ε := m.trans (by linarith)
  have z : placeNorm v 0 ≤ 5*ε := by rw [map_zero]; positivity
  cases w
  · refine ⟨a,0,r*a,0,p,q,?_,by simp,by simp,na.trans le,z,c,z,np.trans le,nq.trans le⟩
    simp [normalized,turn,scalarUnit,poly,RationalSections.LabelHeight.lin]
  have cost : placeNorm v (1-r.val*a.val-p-q) ≤ 5*ε :=
    (map_sub_le_add _ _ _).trans ((add_le_add
      ((map_sub_le_add _ _ _).trans (add_le_add (near_flip _ m) np)) nq).trans_eq (by ring))
  refine ⟨a,1-a.val,r*a,0,p,1-r.val*a.val-p-q,?_,by simp,by simp,na.trans le,
    (near_flip _ na).trans le,c,z,np.trans le,cost⟩
  simp [normalized,reflectTurn,scalarUnit,poly,RationalSections.LabelHeight.lin]

#print axioms norm_window
end ConcreteF.Windows.Observe
