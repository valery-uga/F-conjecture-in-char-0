import ResidualRegular

/-!
# Charging the horizontal frame to the explicit hierarchy

The entire regular horizontal construction, including the adaptive
continuation and all support enlargements displayed here, fits the
second level applied to the continuation. A continuation controlled at
level i consequently leaves a cost of at most i+3. We also compare
this bound directly with the integer used for the example.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000

attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP ExplicitCurve.x0
variable {K : Size} {x i d : ℕ} {T : Table Ground} {α : ℝ}

theorem level_twice (K : Size) (x : ℕ) : K (K x) ≤ H 1 K x :=
  (repeat_size K K (srefl K) (two_le_count x) (Nat.le_refl x)).trans ((H 1).pays K x)

theorem level_after (K : Size) (x : ℕ) : E (K x) ≤ H 1 K x := by
  have step : E (K x) ≤ tick K x 1 := E.mono (K.mono (E.grows x))
  have one := (show 1 ≤ 2 by decide).trans (two_le_count x)
  exact step.trans ((tick_mono K x one).trans (levels_mono (by decide : 0 ≤ 1) K x))

theorem frame_start (K : Size) (big : primeP ≤ x) :
    E (frameSize x) ≤ H 0 K x :=
  (E.mono (E.mono (E.mono (E.mono (star_paid big))))).trans (five_paid K big)

theorem frame_paid (K : Size) (big : primeP ≤ x) :
    frameDepth K x ≤ H 1 (H 1 (H 1 K)) x := by
  let F := H 1 (H 1 K)
  have first := levels_mono (by decide : 0 ≤ 1) K
  have le : H 0 K ≤ F := strans first (pays_call (H 1) (H 1 K))
  have top : H 1 (H 0 K) ≤ F := (H 1).mono first
  exact (top _).trans ((F.mono ((frame_start K big).trans (le x))).trans (level_twice F x))

theorem hierarchy (K : Size) (big : primeP ≤ x) :
    frameDepth K x + 7 ≤ H 2 K x ∧ H 0 K (frameDepth K x) ≤ H 2 K x := by
  let F := H 1 (H 1 (H 1 K))
  have b := budget100 big
  have endStep : H 1 F x ≤ H 2 K x :=
    repeat_level (H 1) (srefl K) (show 4 ≤ count x from
      (show 4 ≤ x by omega).trans ((E.grows x).trans (Nat.le_succ _))) x
  have le : H 0 K ≤ F :=
    strans (levels_mono (by decide : 0 ≤ 1) K)
      (strans (pays_call (H 1) _) (pays_call (H 1) _))
  have t := frame_paid K big
  have low := primeP_prime.two_le.trans (big.trans (F.grows _))
  have seven : 7 ≤ F x := (by omega : 7 ≤ x).trans (F.grows _)
  have add := ((Within.start low t).add (Within.start low seven)).pay
    ((by decide : 1 ≤ 2).trans low)
  exact ⟨add.trans ((level_after F x).trans endStep),
    (le _).trans ((F.mono t).trans ((level_twice F x).trans endStep))⟩

theorem hierarchy_continue (under : K ≤ H i ExplicitCurve.identity) (x : ℕ) :
    H 2 K x ≤ H (i+3) ExplicitCurve.identity x := by
  let M := H (i+2)
  have sub : K ≤ M ExplicitCurve.identity := strans under
    (levels_mono (Nat.le_add_right _ _) ExplicitCurve.identity)
  have left : H 2 K ≤ M K := levels_mono (Nat.le_add_left _ _) K
  exact (left x).trans ((M.mono sub x).trans
    (repeat_level M (srefl ExplicitCurve.identity) (two_le_count x) x))

theorem hierarchy_example (under : K ≤ H i ExplicitCurve.identity)
    (room : i+3 ≤ 10^6) (start : x ≤ x0) : H 2 K x ≤ H (10^6) ExplicitCurve.identity x0 :=
  (hierarchy_continue under x).trans
    ((levels_mono room ExplicitCurve.identity x).trans
      ((H (10^6) ExplicitCurve.identity).mono start))

theorem regular_frame_at (K : Size) (big : primeP ≤ x)
    (ha : (x:ℝ)⁻¹ ≤ α) (ha1 : α ≤ 1)
    (test : T.tests omegaK d) (bd : T.Boundary omegaK d)
    (ex : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card)
    (lim : H 2 K x ≤ d) :
    Nonempty (RegularFrame T K x α) :=
  regular_frame K big ha ha1 test bd ex
    ((Nat.add_le_add_left (by decide : 3 ≤ 7) _).trans ((hierarchy K big).1.trans lim))

#print axioms hierarchy
#print axioms hierarchy_example
#print axioms regular_frame_at
end ConcreteF.TriEnergy.Residual.FixedField
