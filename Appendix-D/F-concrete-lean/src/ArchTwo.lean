import ArchLines

/-! If an additional rational label is active, one of two dilates of the triangle indicator is high. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}
variable {a e z h s₀ : ℚ}

def front (T : Table Ground) (z : ℚ) := TriEnergy.dilate T 0 0 z (half T)
def rear (T : Table Ground) (z : ℚ) := TriEnergy.dilate T (-1) 1 (1-(z:Ground)) (half T)

theorem front_unit (core : Core T) (z : ℚ) : JointWindow.UnitVector T (front T z) :=
  dilate_unit_vector core _ _ _
theorem rear_unit (core : Core T) (z : ℚ) : JointWindow.UnitVector T (rear T z) :=
  dilate_unit_vector core _ _ _

theorem axis_hit {d r : Ground} (i : T.Active)
    (limit : n+n+16 ≤ actionDepth)
    (hd : C d ∈ opSet omegaK n) (hr : C r ∈ opSet omegaK n)
    (nz : r ≠ 0)
    (tri : tricolor (T.colors i (C (d+r*(0-d)))) (T.colors i (C (d+r*(1-d)))) (T.colors i X)) :
    TriEnergy.dilate T (-d) d r (half T) (row T T.core i) = 1/2 := by
  let a := Units.mk0 r nz
  have h : C (-d) ∈ opSet omegaK (n+1) := by rw [map_neg]; exact opSet_neg hd
  have sm := rowOp_small (r:=a) h (opSet_mono _ (Nat.le_succ _) hd) (opSet_mono _ (Nat.le_succ _) hr)
  rw [TriEnergy.dilate,dif_neg nz]
  refine shifted_hit (rowOp (-d) d a) (sm.inv.mono (by omega)) i ?_
  obtain ⟨u,v,w⟩ := axis_images d a
  rw [u,v,w]
  exact tri

theorem either_high (core : Core T) (i : T.Active) (pos : 0 < T.wt i) (on : childAt T x i)
    (sz : Short d z) (limit : d+d+18 ≤ actionDepth) (ok : T.colors i (z:R) ≠ 0) :
    1/2 ≤ front T z (row T T.core i) + rear T z (row T T.core i) := by
  have zero : C (0:Ground) ∈ opSet omegaK d := by rw [map_zero]; exact opSet_zero _ _
  have one : C (1:Ground) ∈ opSet omegaK d := by rw [map_one]; exact opSet_one _ _
  have nz : T.colors i (C (z:Ground)) ≠ 0 := by rwa [map_ratCast]
  have no : ∀ a b, ¬tricolor a a b := by decide +kernel
  rcases other_triangle core pos on (opSet_mono _ (by omega) sz.cast) nz with h|h
  · have zz : (z:Ground) ≠ 0 := by
      intro e
      rw [e,map_zero] at h
      exact no _ _ h
    have l := axis_hit i (by omega) zero sz.cast zz (by simpa using h)
    rw [neg_zero] at l
    exact l.ge.trans (le_add_of_nonneg_right ((rear_unit core z).nn _))
  have zz : 1-(z:Ground) ≠ 0 := by
    intro e
    rw [←sub_eq_zero.mp e,map_one] at h
    exact no _ _ h
  have m : C (1-(z:Ground)) ∈ opSet omegaK (d+1) := by
    rw [map_sub]; exact opSet_sub one sz.cast
  have l := axis_hit i (by omega) (opSet_mono _ (Nat.le_succ _) one) m zz (by simpa using h)
  exact l.ge.trans (le_add_of_nonneg_left ((front_unit core z).nn _))

#print axioms either_high
end ConcreteF.Windows.Arch

