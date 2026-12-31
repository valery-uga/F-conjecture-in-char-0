import ColorReduction

/-! A bounded coefficient net for all integral labels, including fractions
whose original numerator and denominator may both be very large. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization
open ConcreteF.Final ConcreteF.Physical ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.CRT.Lattice (valAt mesh finite_cover mesh_width mesh_pos integral_everywhere sub_cap)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Colors
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
local instance ord : NeZero (3*primeP) := ⟨order_pos.ne'⟩
local instance rat : NeZero ((3*primeP:ℕ):ℚ) := ⟨Nat.cast_ne_zero.mpr order_pos.ne'⟩
local instance cyclo : IsCyclotomicExtension {3*primeP} ℚ Ground :=
  CyclotomicField.isCyclotomicExtension _ _

variable {m n : ℕ} {v : PrimeOf Ground}

theorem scalar_net (big : primeP ≤ n) (depth : m ≤ n)
    (low : Ideal.absNorm v.asIdeal ≤ n) {x : Ground} (hx : valAt v x ≤ 1) :
    ∃ z : Ground, RatFunc.C z ∈ opSet omegaK (P n) ∧ valAt v (x-z) ≤ width v m := by
  let S : Finset (PrimeOf Ground) := {v}
  let i : ↥S := ⟨v,Finset.mem_singleton_self _⟩
  obtain ⟨a,out,h⟩ := finite_cover S (mesh_pos S m) (fun _ => x)
  have e : valAt v (x-a) ≤ width v m := (h i).trans (mesh_width m i)
  have all (w) : valAt w a ≤ 1 := by
    by_cases eq : w = v
    · subst w
      simpa only [sub_sub_cancel] using sub_cap v hx (e.trans (width_le_one _ _))
    exact out w (by simpa [S] using eq)
  obtain ⟨b,rfl⟩ := integral_everywhere a all
  let π := fun _ : Unit => v
  let d := fun _ : Unit => m
  obtain ⟨y,redEq,short⟩ := small_representative omegaK_primitive π d
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => red v m b)
  have cap := Regular.p100 big
  have price := lift_le_P cap (by simp; omega : Fintype.card Unit ≤ n)
    (π := π) (fun _ => low) (m:=d) (fun _ => by unfold d; omega) big
  refine ⟨_,opSet_mono _ price short,?_⟩
  have eq := (norm_le_iff_red v m y b).mpr (redEq ())
  simpa only [sub_sub_sub_cancel_right] using sub_cap v e eq

theorem net (big : primeP ≤ n) (depth : m ≤ n) (low : Ideal.absNorm v.asIdeal ≤ n)
    {x : Pt Ground} (hx : boundedPt v x) :
    ∃ z ∈ points (P n), closePt v m x z := by
  obtain ⟨a,ha,ea⟩ := scalar_net big depth low hx.1
  obtain ⟨b,hb,eb⟩ := scalar_net big depth low hx.2
  exact ⟨(a,b),(mem_points _).mpr ⟨ha,hb⟩,ea,eb⟩

#print axioms net
end ConcreteF.Windows.Colors
