import FourShared

/-! The two horizontal observation experiments have a common interval. -/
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


open Observe.Counts (error steps)
variable {J : Type} [Fintype J] {g : J → Posn Ground} {π : J → AllPlaces Ground}
    {k : Fin 3} {i : ℕ} (a : System T t x j g (Face.star k) π)

def series : Bool → J → Chart T
  | false => a.series false (fun _ => other k)
  | true => a.series (Face.star k) (fun _ => extra k)

theorem choose (big : primeP ≤ t) (le : E t ≤ x) :
    ∃ i, Nonempty (∀ z, Profiles (series a z) (schedule j big le) i (error t)) ∧ i < steps t := by
  refine Observe.select (j0:=j) big le (by decide : Fintype.card Bool ≤ 10)
    (series a) (fun _ => a.drift) (fun _ => a.nonneg) ?_ (fun _ => a.budget) ?_
  · intro z; cases z <;> exact a.norm _ _
  intro z
  cases z
  · exact a.ready _ _ big le (fun _ => other_anchor k)
  exact a.ready _ _ big le (fun _ => extra_anchor k)

theorem named : Horizontal.Named (series a false) (Face.star k) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem partner : Partner (series a false) (series a true) (Face.star k) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => by
    change extra k 0 = X
    unfold extra
    split <;> rfl,fun _ => rfl,fun _ => rfl⟩

open Observe.Counts (base_low front front_high paid)
theorem fit (big : primeP ≤ t) (le : E t ≤ x)
    (l : J) {z : RatFunc Ground}
    (hz : z ∈ box (Face.star k) (π l) (jump j x) ((Pack.reach x:ℝ)⁻¹/2)) :
    z ∈ (series a true l).tests (schedule j big le) i := by
  have up : Counts.base x (steps t) (i+1) ≤ Pack.reach x :=
    jump_budget 20 x ((Nat.sub_le _ _).trans (((paid big).2.2.2.2.2.trans le).trans
      ((Nat.le_succ _).trans (ExplicitCurve.count_ge _))))
  have high := big.trans ((E.grows _).trans (le.trans (base_low x (steps t) (i+1))))
  have w := div_le_div_of_nonneg_right (WordEst.inv_mono (Regular.p100 high) up)
    (by norm_num : (0:ℝ) ≤ 2)
  have large := big.trans ((E.grows _).trans (le.trans ((jump j).grows _)))
  have dep : jump j x + 1 ≤ front (jump j x) (i+1) :=
    (Nat.add_le_add le_rfl (by decide : 1 ≤ 4)).trans
      ((width_cost large).2.2.trans ((E_le_jump 21 _).trans (front_high _ _)))
  exact box_mono (by change jump j x ≤ front (jump j x) (i+1)-1; omega) w hz

#print axioms choose
end ConcreteF.Windows.Arch

