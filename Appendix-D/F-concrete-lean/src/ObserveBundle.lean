import ObserveDesignDepth

/-! The finite measure on the disjoint union of charts used by Note P. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {J : Type} [Fintype J]
    {C : J → Chart T} {U : Finset (Posn Ground)} {i N : ℕ} {s : Schedule N} {e : ℝ}
open ConcreteF.TriEnergy.Tree (equalLaw_law)
open ExplicitCurve (E)
variable {m n M : ℕ} {L : ℝ}
open RationalSections.FourShifts
open Fluct (Quartet)
variable {H K : ℕ}
variable {B : ℕ} {X Y Z : J → RatFunc Ground}

abbrev Designs (C : J → Chart T) (B H M : ℕ) (X Y Z : J → RatFunc Ground) :=
  ∀ j, Design (C j).linear (C j).starred (C j).v B H M (X j) (Y j) (Z j)

namespace Designs
variable (a : Designs C B H M X Y Z)

def system : Experiment J H M :=
  ⟨fun j => (a j).mat,fun j => (a j).r,fun _ => grid M⟩

omit [Fintype J] in
theorem budget (hm : M ≤ B) (hk : K ≤ B) :
    (system a).Budget (matrixDepth B H M) K := by
  have up : lineDepth B ≤ matrixDepth B H M :=
    ((Nat.le_add_right _ 6).trans (line_tiny B H M)).trans (Nat.le_add_right _ _)
  exact ⟨fun j => (a j).bounded,fun j b => opSet_mono _ up ((a j).depth b),
    fun _ b => opSet_mono _ up (grid_small hm b),
    hk.trans ((E.grows B).trans ((line_grows B).trans up))⟩

omit [Fintype J] in
theorem fits (big : primeP ≤ B) (hm : M ≤ B) (hk : K ≤ B)
    (hv : ∀ j, (C j).v ∈ TriEnergy.Residual.FixedField.sites B)
    (le : matrixDepth B H M ≤ s.request i)
    (inc : ∀ j, box (C j).linear (C j).v (matrixDepth B H M) ((B:ℝ)⁻¹/2) ⊆ (C j).tests s i)
    (x : J → Fin 3) (f : Triple (RatFunc Ground) → RatFunc Ground) (g : Triple Ground → Ground)
    (sel : ∀ p, g p = p.1 ∨ g p = p.2.1 ∨ g p = p.2.2)
    (near : ∀ j b, f ((a j).mat.row ((a j).r b)) - (C j).x (x j) ∈
      box (C j).linear (C j).v (lineDepth B+7) (11*margin B)) :
    (system a).Fits C s i K x f g := by
  intro b t
  let r := fun j => (a j).r
  let p := fun j => g (Fluct.trip r (Fluct.digits r (Fluct.independent (fun _ => grid M))) b j t)
  constructor
  · intro j k
    apply inc
    have mem := grid_cost r hm hk j (a j).depth b t g sel k
    have close := point_close big (hv j) (a j).tiny (a j).dir (near j b) mem
    rw [sub_add_eq_add_sub] at close
    exact close
  intro j k l ne
  exact general_up (point_general (l:=f ((a j).mat.row ((a j).r b))) hm
    (a j).tiny (a j).gen (p j) ne) le

#print axioms fits
end Designs
end ConcreteF.Windows.Observe
