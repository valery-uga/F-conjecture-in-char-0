import VecTreeSides
import FRMomEnergyThird

/-!
# The common selection for a horizontal triangle

Both side indicators are treated at once, with weight 1/2 each.
All the offers and tests may be generated independently of the measure.
The estimates here take as input the finite arithmetic experiments at
the nodes. The needed tricolor mass and energy hypotheses are proved
from a finite table, including the discrepancy of the boundary.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k : Type*} [Field k] {J N : Type*} {T : Table k}
    {z : k} {e d : ℕ} {t α : ℝ} {o : Offer kˣ J}

def pairWeight : Fin 2 → ℝ := fun _ => 1/2

theorem pairWeight_law : IsLaw pairWeight := by
  constructor
  · intro i
    norm_num [pairWeight]
  rw [Fin.sum_univ_two]
  norm_num [pairWeight]

abbrev PairMinima (T : Table k) (o : Offer kˣ J) (t : ℝ) :=
  Minima T (action (pairM k) (pairC k)) pairWeight
    (fun _ => indicator T (baseEvent T)) o t

abbrev pairTest (T : Table k) (q : ScalarLaw z e t) :=
  rowTest T pairWeight (pairM k) (pairC k) (fun _ => 1) (fun _ => 0) q

abbrev PairArithmetic (T : Table k) (o : Offer kˣ J) (z : k) (e : ℕ) (t : ℝ) :=
  RowArithmetic T pairWeight (pairM k) (pairC k) (fun _ => 1) (fun _ => 0) o z e t 1

abbrev PairExperiment (T : Table k) (o : Offer kˣ J) (P : ScalarLaw z e t → Prop) :=
  Experiment T pairWeight (pairM k) (pairC k) (fun _ => 1) (fun _ => 0) o 1 P

theorem upper_t (ha : 0 < α) (h1 : α ≤ 1)
    (small : t ≤ (α^3/2^16)/1024) : t ≤ 1/1024 := by
  have b := pow_le_pow_left₀ ha.le h1 3
  linarith only [small,b]

theorem horizontal_selection (T : Table k) (test : T.tests z d)
    (expanded : (T.expand z d).card ≤ 2*T.core.card)
    (ha : 0 < α) (ha1 : α ≤ 1) (ht : 0 < t)
    (small : t ≤ (α^3/2^16)/1024)
    (offers : N → Offer kˣ J) {L : Finset kˣ} (tree : Reaches offers (levels t) L)
    (lim : e+3 ≤ d)
    (arith : ∀ n, PairArithmetic T (offers n) z e t) :
    ∃ n, ∃ a : PairMinima T (offers n) t,
      mass T.wt (fun r => baseEvent T r ∧ ∀ i, a.b i (row T T.core r) < (α^3/2^16)/4) < α := by
  refine row_cover T pairWeight_law ha ht small zero_le_one (by norm_num)
    (baseEvent T) (baseEvent_mass T test) offers tree arith ?_
  intro q A sub hA
  have t64 : t ≤ 1/64 := (upper_t ha ha1 small).trans (by norm_num)
  exact horizontal_weighted T test expanded q.law (fun a => (q.atom a).trans t64)
    Subtype.val Subtype.val_injective q.small lim ha ha1 A sub hA

theorem horizontal_outputs (test : T.tests z d) (ht : 0 ≤ t) (a : PairMinima T o t)
    (i : Fin 2) :
    0 ≤ a.b i ∧ (∀ p, a.b i p ≤ 1) ∧ rootNorm T (a.b i) ≤ 1 ∧
    ∀ x ∈ o.tests, rootNorm T (shift T (rowOp (pairM k i) (pairC k i) x) (a.b i) - a.b i) ≤ 4*t := by
  obtain ⟨pos,bdd,norm⟩ := a.indicator_bounds (baseEvent_mass T test) i
  exact ⟨pos,bdd,norm,a.indicator_drift pairWeight_law.nn ht i (by norm_num [pairWeight])⟩

/-- When several target distributions are prescribed, each can use its
own law q, with the *same* selected vector a.b. The estimate is 66t
since the two-sided finite-core estimate gives t on the input vector. -/
theorem horizontal_experiment (test : T.tests z d)
    (bd : T.Boundary z d) (ex : d*(T.expand z d).card ≤ (d+1)*T.core.card)
    (hd : 0 < d) (sm : 1/(d:ℝ) ≤ t) (lim : e+3 ≤ d)
    (ht : 0 < t) (small : t ≤ 1/1024)
    (a : PairMinima T o t) {P : ScalarLaw z e t → Prop}
    (arith : PairExperiment T o P) :
    ∃ q : ScalarLaw z e t, P q ∧ |pairTest T q a.b - 1/3| ≤ 66*t := by
  let f := fun _ : Fin 2 => indicator T (baseEvent T)
  have size : familySq T pairWeight f = 1 :=
    (indicator_norm T pairWeight_law _).trans (baseEvent_mass T test)
  obtain ⟨q,hq,cmp⟩ := a.experiment pairWeight_law.nn
    (fun _ => finiteVec_indicator T (baseEvent T)) size.le ht zero_le_one small arith
  have raw : |pairTest T q f - 1/3| ≤ t :=
    horizontal_third_weighted T test bd ex hd sm (small.trans (by norm_num))
      q.law q.atom Subtype.val Subtype.val_injective q.small lim
  change |pairTest T q f - pairTest T q a.b| ≤ (61*1+4)*t at cmp
  refine ⟨q,hq,?_⟩
  rw [abs_le] at cmp raw ⊢
  constructor <;> linarith only [cmp.1,cmp.2,raw.1,raw.2]

/-- The numerical use of the two couplings in Note F. -/
theorem horizontal_gap (test : T.tests z d)
    (bd : T.Boundary z d) (ex : d*(T.expand z d).card ≤ (d+1)*T.core.card)
    (hd : 0 < d) (sm : 1/(d:ℝ) ≤ t) (lim : e+3 ≤ d)
    (ht : 0 < t) (small : t ≤ 1/1024)
    (a : PairMinima T o t) {P U : ScalarLaw z e t → Prop}
    (arithP : PairExperiment T o P) (arithU : PairExperiment T o U)
    {C B : ℝ}
    (coupleP : ∀ q : ScalarLaw z e t, P q → |pairTest T q a.b - C| ≤ 12*t)
    (coupleU : ∀ q : ScalarLaw z e t, U q → |pairTest T q a.b - B| ≤ 12*t) :
    |C-B| ≤ 158*t := by
  obtain ⟨q,hq,c⟩ := horizontal_experiment test bd ex hd sm lim ht small a arithP
  obtain ⟨p,hp,b⟩ := horizontal_experiment test bd ex hd sm lim ht small a arithU
  have u := coupleP q hq
  have v := coupleU p hp
  rw [abs_le] at u v c b ⊢
  constructor <;> linarith only [ht,c.1,c.2,b.1,b.2,u.1,u.2,v.1,v.2]

#print axioms horizontal_selection
#print axioms horizontal_outputs
#print axioms horizontal_experiment
#print axioms horizontal_gap
end ConcreteF.TriEnergy.Tree
