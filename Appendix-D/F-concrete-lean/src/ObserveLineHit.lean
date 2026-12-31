import ObserveLinePair
import ObserveMeanRows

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

variable {B M : ℕ} {x y z : J → Fin 3}
def localColor (C : J → Chart T) (U : Finset (Posn Ground)) (b : Rows T J U) (l : RatFunc Ground) :=
  T.read (row T U b.2) ((C b.1).g l)

def LineRule (C : J → Chart T) (U : Finset (Posn Ground)) (s : Schedule N) (i : ℕ) :=
  ∀ b : Rows T J U, 0 < density C U b →
    ∃ S : Finset (RatFunc Ground), LinesOn S (localColor C U b) ∧
      ∀ j u, u ∈ (C b.1).tests s i → (C b.1).x j + u ∈ S

namespace Profiles
variable {q : Fin M → ℝ}

omit [Fintype J] in
theorem hit {j : J → Fin 3} {c : Fin 4} {l : J → Fin M → RatFunc Ground}
    {b : Rows T J U} (nz : av C U q (fun k => (j k,c)) l b ≠ 0) :
    ∃ a, localColor C U b ((C b.1).x (j b.1) + l b.1 a) = c := by
  by_contra! none
  apply nz
  unfold av wgt
  exact Finset.sum_eq_zero fun a _ => by
    simp only [flag_false (show ¬event C U (fun k => (j k,c)) (fun k => l k a) b from none a),mul_zero]

abbrev Lists (C : J → Chart T) (B M : ℕ) (x y z : J → Fin 3) :=
  ∀ j, Three (C j).linear (C j).starred (C j).v B M
    ((C j).x (x j)) ((C j).x (y j)) ((C j).x (z j))

omit [Fintype J] in
theorem absent (rule : LineRule C U s i) (t : Lists C B M x y z)
    (hx : ∀ j a, (t j).first.shift a ∈ (C j).tests s i)
    (hy : ∀ j a, (t j).second.shift a ∈ (C j).tests s i)
    (hz : ∀ j a, (t j).third.shift a ∈ (C j).tests s i)
    (b : Rows T J U) (hb : 0 < density C U b) :
    av C U q (fun j => (x j,1)) (fun j => (t j).first.shift) b = 0 ∨
    av C U q (fun j => (y j,2)) (fun j => (t j).second.shift) b = 0 ∨
    av C U q (fun j => (z j,3)) (fun j => (t j).third.shift) b = 0 := by
  obtain ⟨S,law,mem⟩ := rule b hb
  by_contra! non
  obtain ⟨a,ca⟩ := hit non.1
  obtain ⟨d,cd⟩ := hit non.2.1
  obtain ⟨k,ck⟩ := hit non.2.2
  apply law (t b.1).base (t b.1).dir ((t b.1).first.scalar a)
    ((t b.1).second.scalar d) ((t b.1).third.scalar k)
  · rw [←(t b.1).first.eq]; exact mem _ _ (hx _ _)
  · rw [←(t b.1).second.eq]; exact mem _ _ (hy _ _)
  · rw [←(t b.1).third.eq]; exact mem _ _ (hz _ _)
  · rwa [←(t b.1).first.eq]
  · rwa [←(t b.1).second.eq]
  rwa [←(t b.1).third.eq]

#print axioms absent
end Profiles
end ConcreteF.Windows.Observe
