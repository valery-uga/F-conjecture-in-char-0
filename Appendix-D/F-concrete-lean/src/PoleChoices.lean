import PoleFrame

/-! The three rows of the simple-pole construction in Note O. -/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.SecondChart
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.PoleWork
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable (u : Groundˣ)

def point := 1 + C u.val - C u.val/X
def first : Plane := ⟨1+u.val,0,-u.val,u⁻¹,neg_ne_zero.mpr u.ne_zero⟩
def nextCase : Plane := ⟨1,u.val,-u.val,u⁻¹,neg_ne_zero.mpr u.ne_zero⟩
def third : Plane := ⟨u.val,1,-u.val,1,neg_ne_zero.mpr u.ne_zero⟩
def choice : Fin 3 → Plane := ![first u,nextCase u,third u]

theorem cross_ratio :
    (point u-C u.val)*(X-1) = C (u.val⁻¹)*(point u-1)*(X-C u.val) := by
  have h := (map_ne_zero C).mpr u.ne_zero
  have x := RatFunc.X_ne_zero (K:=Ground)
  rw [point,map_inv₀]
  field_simp
  ring

theorem at_one (i : Fin 3) : (choice u i).chart 1 = point u := by
  rw [Plane.one]
  fin_cases i <;>
    simp [choice,first,nextCase,third,point,Plane.dir] <;> ring

theorem at_X (i : Fin 3) : (choice u i).chart X = if i = 0 then C u.val else X := by
  rw [Plane.var]
  have a := u.ne_zero
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by revert i; decide) with rfl|rfl|rfl <;>
    simp +decide [choice,first,nextCase,third,lin,a]

theorem trichotomy {χ : RatFunc Ground → Fin 4} {S : Finset (RatFunc Ground)}
    (rule : QuartetsOn S χ) (a : C u.val ∈ S) (b : 1 ∈ S) (c : X ∈ S) (d : point u ∈ S)
    (order : seen {0,1,X} χ) (left : χ (C u.val) = χ 0) (right : χ (C (1+u.val)) = χ 1) :
    ∃ i, seen {0,1,X} (χ ∘ (choice u i).chart) := by
  have tri := seen_three.mp order
  have all : TriEnergy.tricolor (χ 0) (χ 1) (χ X) := by
    have h (k : Fin 4) (hk : k ∈ ({1,2,3}:Finset (Fin 4))) :
        χ 0 = k ∨ χ 1 = k ∨ χ X = k := by
      rw [← tri] at hk
      simpa only [Finset.mem_insert,Finset.mem_singleton,eq_comm] using hk
    exact ⟨h _ (by simp),h _ (by simp),h _ (by simp)⟩
  have dist : χ 0 ≠ χ 1 ∧ χ 0 ≠ χ X ∧ χ 1 ≠ χ X :=
    (by decide : ∀ i j k : Fin 4, TriEnergy.tricolor i j k → i ≠ j ∧ i ≠ k ∧ j ≠ k) _ _ _ all
  rcases rule _ a _ b _ c _ d _ (cross_ratio u) (left.trans_ne dist.1)
    (left.trans_ne dist.2.1) dist.2.2 with h|h|h
  · refine ⟨1,seen_three.mpr ?_⟩
    simp only [Function.comp_apply,at_one,at_X,Plane.zero]
    change ({χ (C 1),χ (point u),χ X} : Finset _) = _
    rw [map_one,h,left,←tri]
    ext; simp; tauto
  · refine ⟨2,seen_three.mpr ?_⟩
    simp only [Function.comp_apply,at_one,at_X,Plane.zero]
    change ({χ (C u.val),χ (point u),χ X} : Finset _) = _
    rw [left,h,tri]
  refine ⟨0,seen_three.mpr ?_⟩
  simp only [Function.comp_apply,at_one,at_X,Plane.zero]
  change ({χ (C (1+u.val)),χ (point u),χ (C u.val)} : Finset _) = _
  rw [right,h,left,←tri]
  ext; simp; tauto

#print axioms trichotomy
end ConcreteF.Windows.PoleWork
