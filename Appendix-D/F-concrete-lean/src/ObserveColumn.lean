import ObserveClear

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

structure Experiment (J : Type) (H M : ℕ) where
  z : J → Quartet Ground
  r : J → Fin H → Ground
  u : J → Fin M → Ground

namespace Experiment
variable (D : Experiment J H M)

def point (j : J) (b : Fin H) (t : Fluct.Draw (Fin H) (Fin M) K)
    (f : Triple (RatFunc Ground) → RatFunc Ground) (g : Triple Ground → Ground) (a : Fin M) :=
  f ((D.z j).row (D.r j b)) +
    RatFunc.C (g (Fluct.trip D.r (Fluct.digits D.r (Fluct.independent D.u)) b j t) + D.u j a) * (D.z j).h

def Fits (C : J → Chart T) (s : Schedule N) (i K : ℕ) (x : J → Fin 3)
    (f : Triple (RatFunc Ground) → RatFunc Ground) (g : Triple Ground → Ground) :=
  ∀ b (t : Fluct.Draw (Fin H) (Fin M) K),
    (∀ j a, D.point j b t f g a - (C j).x (x j) ∈ (C j).tests s i) ∧
    ∀ j a d, a ≠ d → General (C j).linear (C j).starred (s.request i)
      (D.point j b t f g d - D.point j b t f g a)

theorem column (p : Profiles C s i e) (supp : supported C U) (norm : ∑ j, sqNorm T (C j).f ≤ 1)
    (b : Precision s i m n M e L) (x : J → Fin 3)
    (f : Triple (RatFunc Ground) → RatFunc Ground) (g : Triple Ground → Ground)
    (fit : D.Fits C s i K x f g) :
    Fluct.column (density C U) K (fun y => D.r y.1) (fun y => D.u y.1)
      (TriEnergy.Tree.equalLaw M)
      (Fluct.matrixRead (fun y => D.z y.1) (fun y => D.r y.1) (localColor C U) f)
      (fun _ => p.atSlot U x) g L := by
  refine ⟨fun _ _ y => p.freq_range _ y,?_⟩
  intro l c t
  let moves := fun j a => D.point j l t f g a - (C j).x (x j)
  have gen (j a d) (ne : a ≠ d) : General (C j).linear (C j).starred (s.request i)
      (moves j d - moves j a) := by
    rw [show moves j d - moves j a = D.point j l t f g d - D.point j l t f g a by unfold moves; ring]
    exact (fit l t).2 j a d ne
  have cmp := p.mean_rows supp norm b.nonneg b.unit b.msize b.nsize b.num b.powers
    (equalLaw_law b.count) (fun _ => le_rfl) (inv_nonneg.mpr (Nat.cast_nonneg _)) b.price
    (fun j => (x j,c)) moves (fit l t).1 gen
  have eq (y : Rows T J U) (a) :
      event C U (fun j => (x j,c)) (fun j => moves j a) y =
        (localColor C U y (D.point y.1 l t f g a) = c) := by
    simp only [event,color,moves,add_sub_cancel,localColor]
  simp only [Profiles.av,wgt,eq] at cmp
  exact cmp

#print axioms column
end Experiment
end ConcreteF.Windows.Observe
