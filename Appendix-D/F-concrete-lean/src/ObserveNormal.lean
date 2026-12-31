import ObserveRows
import FluctuationTransfer
import FluctuationScarce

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

namespace Profiles
variable (p : Profiles C s i e)

def freq (U : Finset (Posn Ground)) (j : J → Slot) : Rows T J U → ℝ :=
  sampleAt U (fun k => (p.p k).freq (j k))

def atSlot (U : Finset (Posn Ground)) (j : J → Fin 3) (c : Fin 4) : Rows T J U → ℝ :=
  p.freq U (fun k => (j k,c))

theorem freq_range (j : J → Slot) (b : Rows T J U) :
    p.freq U j b ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨?_,?_⟩
  · exact wgt_nn (p.p b.1).law.nn (fun _ => flag_nn _)
  exact (p.p b.1).law.le (fun _ => flag_le _)

theorem four (c : Fin 4) :
    flag (c = 0) + flag (c = 1) + flag (c = 2) + flag (c = 3) = 1 := by
  fin_cases c <;> simp +decide [flag]

theorem normal (j : J → Fin 3) : Fluct.Normal (p.atSlot U j) := by
  intro b
  simp only [atSlot,freq,sampleAt,Chart.Profile.freq,avgShift,mix,shift,Chart.indicator,bit]
  rw [←wgt_add,←wgt_add,←wgt_add]
  simp only [four,(p.p b.1).law.const]

end Profiles

def color (C : J → Chart T) (U : Finset (Posn Ground)) (z : J → RatFunc Ground)
    (b : Rows T J U) := T.read (row T U b.2) ((C b.1).g (z b.1))

def event (C : J → Chart T) (U : Finset (Posn Ground)) (j : J → Slot)
    (u : J → RatFunc Ground) (b : Rows T J U) :=
  color C U (fun l => (C l).x (j l).1 + u l) b = (j b.1).2

omit [Fintype J] in
theorem event_shift (j : J → Slot) (u : J → RatFunc Ground) (b : Rows T J U) :
    sampleAt U (fun l => shift T ((C l).action (u l)) ((C l).indicator (j l))) b =
      flag (event C U j u b) := by
  rw [sampleAt,Chart.action,Chart.indicator,translate_bit]
  rfl

#print axioms Profiles.normal
end ConcreteF.Windows.Observe
