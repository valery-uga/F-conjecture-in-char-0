import ArchProfiles

/-! The failure probability for a named horizontal observation, at a single place. -/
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

def colorsAt (q : Paint) (star : Bool) (χ : RatFunc Ground → Fin 4) :=
  q.val (χ X) = 1 ∧ q.val (χ 0) = 2 ∧ q.val (χ (endpoint star)) = 3

theorem one_named (core : Core T) (big : primeP ≤ t) (le : E t ≤ x)
    (room : jump 24 (jump j x) ≤ actionDepth) (ht : 0 < τ) (one : τ ≤ 1)
    (l : J) (q : Paint) (z : RatFunc Ground)
    (hz : z ∈ box (Face.star k) (π l) (jump j x) ((Pack.reach x:ℝ)⁻¹/2)) :
    mass T.wt (fun b => τ ≤ atCore T (a.f l) b ∧
      colorsAt q (Face.star k) (T.colors b ∘ g l) ∧ q.val (T.colors b (g l (X+z))) ≠ 1) ≤
      36*Real.sqrt (Counts.loss t)/τ^2 := by
  obtain ⟨i,⟨p⟩,hi⟩ := choose a big le
  let D := series a false
  let U := expanded T
  let G := fun b : Rows T J U =>
    τ ≤ (D b.1).f (row T U b.2) ∧ colorsAt q (Face.star k) (localColor D U b)
  let z' : J → RatFunc Ground := fun j => if j = l then z else 0
  have mem (j' : J) : z' j' ∈ (series a true j').tests (schedule j big le) i := by
    apply fit a
    by_cases e : j' = l
    · subst j'; simpa only [z',if_true] using hz
    rw [show z' j' = 0 from if_neg e]
    exact zero_box (by positivity)
  have rates := Counts.timed j big le ((jump_order (by decide : 23 ≤ 24) _).trans room) hi
  have bd := Horizontal.transfer (named a) (partner a) (p false) (p true)
    (a.support _ _ big le room) (a.norm _ _) rates (Counts.small_errors big).1 (top big)
    core (Finset.Subset.refl _) z' mem q G ht (fun _ e => e.1) (fun _ e => e.2)
  let R := fun b => τ ≤ atCore T (a.f l) b ∧
    colorsAt q (Face.star k) (T.colors b ∘ g l) ∧ q.val (T.colors b (g l (X+z))) ≠ 1
  let F := fun j b => j = l ∧ R b
  have sm : mass T.wt R ≤ ∑ j, mass T.wt (F j) := by
    have h := Finset.single_le_sum (f:=fun j => mass T.wt (F j))
      (fun _ _ => mass_nn T.wt_nn _) (Finset.mem_univ l)
    exact (mass_mono T.wt_nn (fun _ h => ⟨rfl,h⟩)).trans h
  refine sm.trans ((core_sum F _ ?_).trans bd)
  rintro l' b ⟨rfl,seen,col,no⟩
  refine ⟨⟨?_,col⟩,?_⟩
  · exact trim_hit (b:=Counts.cutoffDepth (jump j x)) one (Counts.duration_pos big)
      (u:=row T T.core b) b.1.property seen
  change q.val (T.colors b (g l' (X+z' l'))) ≠ 1
  rw [show z' l' = z from if_pos rfl]
  exact no

#print axioms one_named
end ConcreteF.Windows.Arch

