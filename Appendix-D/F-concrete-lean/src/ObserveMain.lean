import ObserveCore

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
variable {v : J → AllPlaces Ground} {d : J → Face}
open ConcreteF.Row (core_subset_expand)
open TriEnergy.Signed (atCore)

namespace Pack
variable (a : Pack T t x j0 d v) {τ : ℝ}

def hit (a : Pack T t x j0 d v) (τ : ℝ) (j : J) (b : T.Active) :=
  (d j).named (T.colors b) ∧ τ ≤ atCore T (a.main.f j) b ∧
    ∀ k, τ ≤ atCore T ((a.side k).f j) b

theorem parent {B : ℕ} (xb : x ≤ B) :
    Parent (a.series none) d B := by
  have m (j) := a.labels j
  exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun j => (m j).x0.mono xb,fun j => (m j).x1.mono xb,fun j => (m j).x2.mono xb,
    a.main.unit _ _⟩

def reach (x : ℕ) := jump 21 x

theorem fit (big : primeP ≤ t) (le : E t ≤ x) {i : ℕ} (_hi : i < steps t)
    (j : J) {u : RatFunc Ground}
    (hu : u ∈ box true (v j) (jump j0 x) ((reach x:ℝ)⁻¹/2)) :
    u ∈ (a.series none j).tests (schedule j0 big le) i := by
  have up : Counts.base x (steps t) (i+1) ≤ reach x :=
    jump_budget 20 x ((Nat.sub_le _ _).trans (((paid big).2.2.2.2.2.trans le).trans
      ((Nat.le_succ _).trans (ExplicitCurve.count_ge _))))
  have high := big.trans ((E.grows _).trans (le.trans (base_low x (steps t) (i+1))))
  have w := div_le_div_of_nonneg_right (WordEst.inv_mono (Regular.p100 high) up)
    (by norm_num : (0:ℝ) ≤ 2)
  have large := big.trans ((E.grows _).trans (le.trans ((jump j0).grows _)))
  have dep : jump j0 x + 1 ≤ front (jump j0 x) (i+1) :=
    (Nat.add_le_add le_rfl (by decide : 1 ≤ 4)).trans
      ((width_cost large).2.2.trans ((E_le_jump 21 _).trans (front_high _ _)))
  exact box_mono (by change jump j0 x ≤ front (jump j0 x) (i+1)-1; omega) w hu

#print axioms fit
end Pack
end ConcreteF.Windows.Observe
