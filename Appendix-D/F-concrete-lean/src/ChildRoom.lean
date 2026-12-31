import ChildSideDefs
import RegularBound

/-! # Placing the normalized returns inside the original arithmetic schedule -/
open scoped Classical
open ExplicitCurve (P E H)
open ConcreteF.Final ConcreteF.Windows
noncomputable section
namespace ConcreteF.Child
set_option maxHeartbeats 1080000
set_option maxRecDepth 4900
attribute [local irreducible] ConcreteF.primeP

theorem K_le : ChildSide.K ≤ H 2 ExplicitCurve.identity := by
  intro x
  have a := Budget.E_le_level 1 x
  have b := (E.mono (Budget.E_le_level 0 x)).trans
    ((Budget.E_le_level 0 _).trans (Pencil.twice_size ExplicitCurve.identity 0 x))
  exact (E.mono b).trans ((Budget.E_le_level 1 _).trans (Pencil.twice_size _ 1 _))

variable {p u : ℕ}

theorem side_cost (u : ℕ) : H 1 ChildSide.K (jump 20 u) ≤ jump 21 u := by
  have h := TriEnergy.Residual.FixedField.hierarchy_continue (i:=2) K_le (jump 20 u)
  have e : H 1 ChildSide.K (jump 20 u) ≤ H 2 ChildSide.K (jump 20 u) :=
    ExplicitCurve.levels_mono (by decide) _ _
  have f : H 1 ChildSide.K (jump 20 u) ≤ jump 5 (jump 20 u) := by
    rw [jump_eq 5]; exact e.trans h
  exact f.trans (jump_comp (by decide : 5 < 21) (by decide))

theorem side_limit (big : primeP ≤ u) :
    H 1 ChildSide.K (jump 20 u)+3*(u+5)+19 ≤ jump 24 u := by
  have l := Regular.p100 big
  have q := (jump 21).grows u
  have h := side_cost u
  exact (show _ ≤ 4*jump 21 u+40 by omega).trans ((RayStage.fit (l.trans q)).trans
    ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide))))

theorem marker_depth (big : primeP ≤ u) (le : p ≤ jump 7 u) :
    ChildSide.depth (jump 20 u) p (u+5) ≤ jump 24 u := by
  have a : E (E (H 1 ChildSide.K (jump 20 u))) ≤ jump 23 u :=
    Price.budget (Price.budget (side_cost u))
  have b : E p ≤ jump 23 u :=
    (Price.budget le).trans (jump_order (by decide) _)
  have c := (jump 23).grows u
  have d := (Regular.p100 big).trans c
  unfold ChildSide.depth
  exact (show _ ≤ 4*jump 23 u+40 by omega).trans ((RayStage.fit d).trans
    ((P_le_jump 23 _).trans (jump_twice _ _)))

theorem scalar_limit (big : primeP ≤ u) : CRT.scalarBound primeP ≤ jump 20 u :=
  (SecondChart.scalarBound_le_P le_rfl).trans ((P.mono big).trans (P_le_jump 20 _))

theorem level_limit (u : ℕ) : E (E u) ≤ jump 20 u :=
  (Price.budget (E_le_jump 0 _)).trans (jump_order (by decide) _)

theorem base_limit (u : ℕ) : E (P (jump 100 u)) ≤ jump 102 u :=
  Price.budget ((P_le_jump 100 _).trans (jump_twice 100 _))

theorem cheap_chart (big : primeP ≤ u) : u+5 ≤ jump 100 u :=
  (Nat.add_le_add (le_refl _) (by decide : 5 ≤ 9)).trans
    ((SecondChart.plus_nine (Regular.p100 big)).trans (P_le_jump _ _))

#print axioms side_cost
#print axioms side_limit
#print axioms marker_depth
#print axioms base_limit
end ConcreteF.Child
