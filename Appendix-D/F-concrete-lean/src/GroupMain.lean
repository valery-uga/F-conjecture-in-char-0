import GroupRefresh

/-! A bounded witness for the full quadratic group supplies both its
quadratic chart and the linear restriction used in the starred case. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Counts

variable {T : Table Ground} {J : Type} [Fintype J] {t x j0 : ℕ}
open RatFunc (X C)
open ConcreteF.SecondChart
open Horizontal
open Regular
open LinearChild (loss pos)
open RationalSections.Localization (placeNorm)
variable {s w : ℕ}

theorem rate (big : primeP ≤ w) (low : jump 1000 w ≤ t) : error t/100 ≤ initialRate w := by
  have hi := big.trans ((jump 1000).grows _)
  have cap := hi.trans low
  have grow := (Counts.order cap).1.trans (Counts.bounds cap).2.2.2
  have h : error t ≤ initialRate w := WordEst.inv_mono (p100 hi) (low.trans grow)
  exact (div_le_self (show 0 ≤ error t from inv_nonneg.mpr (Nat.cast_nonneg _)) (by norm_num)).trans h

theorem System.constant
    (a : System T t x j0 (fun _ => 1) false (Subtype.val : ↥(sites s) → AllPlaces Ground))
    (big : primeP ≤ w) (low : jump 1000 w ≤ t) :
    placed T 1 s (cutoffDepth (jump j0 x)) x (initialRate w) a.f := by
  refine ⟨fun j => (a.supply j).finite,fun j => (a.supply j).pos,a.size,a.d,
    a.cost.trans (pow_le_pow_left₀ (by unfold error; positivity) (rate big low) 2),?_⟩
  intro j g hg
  obtain ⟨y,sy,hy,rfl⟩ := (placeShifts_mem _ _).mp hg
  have h : placeNorm j.val y ≤ (x:ℝ)⁻¹ := hy _ (Finset.mem_singleton_self _)
  have z : C (0:Ground) ∈ opSet omegaK (cutoffDepth (jump j0 x)) := by
    rw [map_zero]; exact opSet_zero _ _
  have zz : placeNorm j.val 0 ≤ (x:ℝ)⁻¹ := by rw [map_zero]; positivity
  have mem : C y ∈ box false j.val (cutoffDepth (jump j0 x)) (x:ℝ)⁻¹ :=
    mem_box.mpr ⟨0,0,y,by simp [poly],by simp,z,z,sy,zz,zz,h⟩
  have test := (a.supply j).drift _ (translation_motion (by positivity) mem)
    (by simpa using small_translation sy)
  simpa [Row.motion] using test

#print axioms System.constant
end ConcreteF.Windows.Observe
