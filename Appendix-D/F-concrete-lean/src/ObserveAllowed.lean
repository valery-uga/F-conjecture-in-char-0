import ObserveSchedule

/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy
variable {N : ℕ}
variable {T : Table Ground} {g : Posn Ground} {f : T.Point → ℝ} {δ : ℝ}

theorem translation_motion {R : ℝ} (nn : 0 ≤ R) {h : RatFunc Ground}
    (hh : h ∈ box linear v d R) :
    ChartMotion (placeNorm v) R linear starred (translation h) := by
  obtain ⟨a,b,c,rfl,lin,_,_,_,ha,hb,hc⟩ := mem_box.mp hh
  have z : placeNorm v (0:Ground) ≤ R := by rwa [map_zero]
  refine ⟨1,0,1,a,b,c,?_,lin,fun _ => rfl,?_,z,?_,ha,hb,hc⟩
  · ext1 y
    simp [motion_apply]
  · simpa only [Units.val_one,sub_self] using z
  simpa only [Units.val_one,sub_self] using z

namespace Schedule

def moves (s : Schedule N) (T : Table Ground) (g : Posn Ground)
    (linear starred : Bool) (v : AllPlaces Ground) (f : T.Point → ℝ) (δ : ℝ) :=
  ∀ i < N, ∀ y, ChartMotion (placeNorm v) (s.B (i+1):ℝ)⁻¹ linear starred y →
    small omegaK (5*s.D (i+1)+20) (g*y*g⁻¹) → rootNorm T (shift T (g*y*g⁻¹) f - f) ≤ δ

variable {s : Schedule N} {i : ℕ}

theorem moves.translation_test (h : s.moves T g linear starred v f δ) (hi : i < N)
    {y : RatFunc Ground} (hy : y ∈ s.ladder.tests i linear v)
    (hg : small omegaK (s.D i) g) :
    rootNorm T (shift T (translateAt g y) f - f) ≤ δ := by
  have nn : 0 ≤ (s.B (i+1):ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have sub : y ∈ box linear v (s.D (i+1)-1) (s.B (i+1):ℝ)⁻¹ :=
    box_mono le_rfl (by change (s.B (i+1):ℝ)⁻¹/2 ≤ _; linarith only [nn]) hy
  have dep : y ∈ opSet omegaK (s.D (i+1)-1+4) := (Finset.mem_filter.mp sub).1
  have le := (E.grows _).trans (s.later i hi)
  refine h i hi _ (translation_motion nn sub) ?_
  exact ((hg.mul (small_translation dep)).mul hg.inv).mono (by omega)

#print axioms moves.translation_test

end Schedule
end ConcreteF.Windows.Observe
