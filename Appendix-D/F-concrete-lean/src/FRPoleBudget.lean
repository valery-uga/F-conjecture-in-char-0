import FRPoleStage
import ChartNetBudget
import CRTArithmetic

/-!
# Size of a complete family of period probes

A single application of E bounds the digit support, candidate list, number
of comparison pairs and all their label depths. The input size bounds only
the field data, old labels, both quotient depths and number of places.
-/

open scoped Classical NumberField
open NumberField
open ConcreteF.Final ConcreteF.Final.PoleData ConcreteF.CRT ConcreteF.SecondChart
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF

namespace PeriodBudget
variable {x : ℕ}

theorem pi_card {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → Type*} [∀ v, Fintype (A v)] {j : ℕ}
    (base : 2 ≤ x) (small : Fintype.card V ≤ x)
    (per : ∀ v, Within x j (Fintype.card (A v))) :
    Within x (j+1) (Fintype.card (∀ v, A v)) := by
  let r := ExplicitCurve.repeatFn P.eval j x
  have h : Within x j r := ⟨base,le_rfl⟩
  refine (h.pow (Within.start base small)).weaken ?_
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _ : V, r := Finset.prod_le_prod' fun i _ => (per i).le
    _ = _ := by rw [Finset.prod_const,Finset.card_univ]

theorem local_card {R : Type*} [CommRing R] [Fintype R] {ζ : R} (base : 3 ≤ x)
    (small : Within x 1 (Fintype.card R)) :
    Within x 3 (Fintype.card (DrawMatrices ζ)) := by
  have c := Within.start (by omega : 2 ≤ x) base
  apply ((small.pow c).pow c).weaken
  refine (Fintype.card_le_of_injective (fun a : DrawMatrices ζ => a.val)
    Subtype.val_injective).trans ?_
  rw [← Fintype.card_congr (Matrix.of : (Fin 3 → Fin 3 → R) ≃ Mat3 R)]
  simp only [Fintype.card_fun,Fintype.card_fin,le_refl]

theorem local_sizes {R A C : Type*} [Fintype R] [Fintype A] [Fintype C] {d : ℕ}
    (large : 500 ≤ x)
    (dr : Within x 1 (Fintype.card R)) (da : Within x 2 (Fintype.card A))
    (dc : Within x 5 (Fintype.card C)) (depth : Within x 1 d) :
    shiftDepth d R A C + 11 ≤ E x ∧
    Fintype.card (Check R A C) ≤ E x ∧
    Fintype.card (Codes R A C) ≤ E x ∧
    Fintype.card (Word R (Arguments C A)) ≤ E x := by
  have b : 2 ≤ x := by omega
  have two := Within.start b b
  have three := Within.start b (by omega : 3 ≤ x)
  have four := Within.start b (by omega : 4 ≤ x)
  have eight := Within.start b (by omega : 8 ≤ x)
  have eleven := Within.start b (by omega : 11 ≤ x)
  have triples := da.mul (da.mul da)
  have arguments := two.mul (dc.mul triples)
  have digits := dr.mul arguments
  have words := (four.mul dr).pow digits
  have codes := arguments.mul (dr.mul (words.mul three))
  have comparisons := (two.mul triples).mul ((dr.mul words).mul (two.mul two))
  have steps := ((((depth.add codes).add (four.mul dr)).add digits).add eight).add eleven
  simp only [shiftDepth,Codes,Check,Arguments,Word,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fun,Fintype.card_fin]
  exact ⟨steps.pay (by omega),comparisons.pay (by omega),codes.pay (by omega),words.pay (by omega)⟩

def Sizes (x d : ℕ) (R A C : Type*) [Fintype R] [Fintype A] [Fintype C] :=
  shiftDepth d R A C + 11 ≤ E x ∧
  Fintype.card (Check R A C) ≤ E x ∧
  Fintype.card (Codes R A C) ≤ E x ∧
  Fintype.card (Word R (Arguments C A)) ≤ E x

theorem sized {R A C : Type*} [Fintype R] [Fintype A] [Fintype C] {d : ℕ}
    (large : 500 ≤ x) (dr : Within x 1 (Fintype.card R))
    (da : Within x 2 (Fintype.card A)) (dc : Within x 5 (Fintype.card C))
    (depth : Within x 1 d) : Sizes x d R A C :=
  local_sizes large dr da dc depth

theorem room_sum {a b : ℕ} (base : 100 ≤ x) (ha : a ≤ x) (hb : b ≤ x) :
    a+10+b+4 ≤ E x := by
  have k : 2 ≤ x := by omega
  have l := (Within.start k ha).add (Within.start k (by omega : 10 ≤ x))
  exact ((l.add (Within.start k hb)).add (Within.start k (by omega : 4 ≤ x))).pay (by omega)

end PeriodBudget

namespace Scales
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable (Q : Scales)

/-- The same initial size also works when the finite tests have been
requested at different precisions at the same place. -/
structure PeriodSize (x : ℕ) : Prop where
  old : Q.d ≤ x
  count : Fintype.card Q.V ≤ x
  residue : ∀ v, Ideal.absNorm (Q.place v).asIdeal ≤ x
  matrix : ∀ v, Q.m v ≤ x
  period : ∀ v, Q.n v ≤ x

namespace PeriodSize
open PeriodBudget
variable {Q} {x : ℕ} (h : Q.PeriodSize x)
include h

theorem large : 500 ≤ x :=
  (show 500 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans (Q.big.trans h.old))

theorem base : 2 ≤ x := (show 2 ≤ 500 by decide).trans h.large

theorem first (v : Q.V) : Within x 1 (Fintype.card (Q.R v)) := by
  rw [ring_size]
  exact (Within.start h.base (h.residue v)).pow (Within.start h.base (h.matrix v))

theorem second (v : Q.V) : Within x 1 (Fintype.card (Q.R' v)) := by
  rw [ring_size]
  exact (Within.start h.base (h.residue v)).pow (Within.start h.base (h.period v))

theorem constants : Within x 2 (Fintype.card Q.Constants) :=
  pi_card h.base h.count h.second

theorem samples : Within x 5 (Fintype.card Q.PoleArguments) := by
  have each (v : Q.V) : Within x 3 (Fintype.card (DrawMatrices (Q.ζ v))) :=
    local_card ((by decide : 3 ≤ 500).trans h.large) (h.first v)
  have draw : Within x 4 (Fintype.card Q.Draw) := pi_card h.base h.count each
  change Within x 5 (Fintype.card (TripleIndex × Q.Draw))
  rw [Fintype.card_prod,number_of_triples]
  exact (Within.start h.base ((by decide : 432 ≤ 500).trans h.large)).mul draw

theorem base_depth : Within x 1 Q.periodDepth := by
  have big := (by decide : 100 ≤ 500).trans h.large
  refine Within.single h.base (max_le ?_ ?_)
  · exact (Nat.add_le_add h.old (by decide : 8 ≤ 9)).trans (plus_nine big)
  exact lift_le_P big h.count h.residue (m := Q.n) (fun v =>
    (h.period v).trans (by omega)) (Q.big.trans h.old)

theorem sizes (v : Q.V) :
    Sizes x Q.periodDepth (Q.R' v) Q.Constants Q.PoleArguments :=
  sized h.large (h.second v) h.constants h.samples h.base_depth

theorem room {n : ℕ} (hn : E x ≤ n) (work : n ≤ depth 999996) : Q.PoleRoom n := by
  refine ⟨fun v => (h.sizes v).1.trans hn,?_⟩
  have xn : x ≤ n := (E.grows x).trans hn
  have m := room_sum (((by decide : 100 ≤ 500).trans h.large).trans xn) (h.old.trans xn)
    (le_refl n)
  exact m.trans ((E.mono work).trans (depth_growth 999996))

theorem first_room (work : x ≤ depth 999995) : Q.PoleRoom (E x) :=
  h.room le_rfl ((E.mono work).trans (depth_growth 999995))

end PeriodSize

#print axioms PeriodSize.sizes
#print axioms PeriodSize.room
#print axioms PeriodSize.first_room
end Scales
end ConcreteF
