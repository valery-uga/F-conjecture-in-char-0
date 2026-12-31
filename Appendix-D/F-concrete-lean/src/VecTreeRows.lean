import VecTreeTriangle

/-!
# The arithmetic interface for row dilations in the labeled triangle

All support points are actual scalars in the coefficient field. The atom
bound and expression bound are part of the data of an admissible law.
An experiment can impose additional conditions on the law, for example
the coupling required in the two horizontal comparisons.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k : Type*} [Field k] {I J N : Type*} [Fintype I]

structure ScalarLaw (z : k) (e : ℕ) (t : ℝ) where
  support : Finset k
  p : ↥support → ℝ
  law : IsLaw p
  atom : ∀ a, p a ≤ t
  small : ∀ a : ↥support, RatFunc.C a.val ∈ opSet z e

def rowTest (T : Table k) (w : I → ℝ) (m c l u : I → k)
    {z : k} {e : ℕ} {t : ℝ} (q : ScalarLaw z e t) :=
  energy T m c w q.p Subtype.val l u

def RowArithmetic (T : Table k) (w : I → ℝ) (m c l u : I → k)
    (o : Offer kˣ J) (z : k) (e : ℕ) (t d : ℝ) : Prop :=
  Arithmetic T (action m c) w o t d
    (fun q : ScalarLaw z e t => rowTest T w m c l u q)

def Experiment (T : Table k) (w : I → ℝ) (m c l u : I → k)
    (o : Offer kˣ J) {z : k} {e : ℕ} {t : ℝ} (d : ℝ) (P : ScalarLaw z e t → Prop) : Prop :=
  Arithmetic T (action m c) w o t d
    (fun q : Subtype P => rowTest T w m c l u q.val)

variable {T : Table k} {z : k} {e : ℕ} {t d : ℝ} {m c l u : I → k}
    {w : I → ℝ} {o : Offer kˣ J} {P : ScalarLaw z e t → Prop}

theorem Experiment.drop (ex : Experiment T w m c l u o d P) :
    RowArithmetic T w m c l u o z e t d := by
  intro f hf size σ hσ hσ' tests
  obtain ⟨q,hq⟩ := ex f hf size σ hσ hσ' tests
  exact ⟨q.val,hq⟩

theorem rowTest_compatible (T : Table k) (hw : ∀ i, 0 ≤ w i) (m c l u : I → k)
    (q : ScalarLaw z e t) :
    Compatible T (action m c) w (rowTest T w m c l u q) :=
  energy_compatible w hw q.law Subtype.val m c l u

theorem Minima.experiment {f : Vectors T I} (a : Minima T (action m c) w f o t)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, FiniteVec T (f i)) (size : familySq T w f ≤ 1)
    (ht : 0 < t) (hd : 0 ≤ d) (small : t ≤ 1/1024)
    (arith : Experiment T w m c l u o d P) :
    ∃ q : ScalarLaw z e t, P q ∧
      |rowTest T w m c l u q f - rowTest T w m c l u q a.b| ≤ (61*d+4)*t := by
  obtain ⟨⟨q,hq⟩,cmp⟩ := a.comparison hw hf size ht hd small
    (E := fun q : Subtype P => rowTest T w m c l u q.val) arith
    (fun q => rowTest_compatible T hw m c l u q.val)
  exact ⟨q,hq,cmp⟩

theorem row_cover (T : Table k) (hw : IsLaw w)
    {α : ℝ} (ha : 0 < α) (ht : 0 < t) (small : t ≤ (α^3/2^16)/1024)
    (hd : 0 ≤ d) (h3 : d ≤ 3)
    (W : T.Active → Prop) (size : mass T.wt W = 1)
    (offers : N → Offer kˣ J) {L : Finset kˣ} (tree : Reaches offers (levels t) L)
    (arith : ∀ n, RowArithmetic T w m c l u (offers n) z e t d)
    (lower : ∀ q : ScalarLaw z e t, ∀ A : T.Active → Prop, (∀ i, A i → W i) →
      α ≤ mass T.wt A → α^3/2^16 ≤ rowTest T w m c l u q (fun _ => indicator T A)) :
    ∃ n, ∃ a : Minima T (action m c) w (fun _ => indicator T W) (offers n) t,
      mass T.wt (fun r => W r ∧ ∀ i, a.b i (row T T.core r) < (α^3/2^16)/4) < α :=
  triangle_cover T (action m c) hw ha ht small hd h3 W size offers tree
    (fun q : ScalarLaw z e t => rowTest T w m c l u q) arith lower

theorem Minima.component {f : Vectors T I} (a : Minima T (action m c) w f o t)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, FiniteVec T (f i))
    (ht : 0 ≤ t) (x : kˣ) (hx : x ∈ o.tests)
    (i : I) (wi : 1/4 ≤ w i) :
    rootNorm T (shift T (rowOp (m i) (c i) x) (a.b i) - a.b i) ≤ 4*t := by
  let v := move T (action m c) x a.b - a.b
  have dr : familySq T w v ≤ (2*t)^2 :=
    sq_of_norm hw (a.drift hw hf ht x hx)
  have rem : w i * sqNorm T (v i) ≤ familySq T w v :=
    Finset.single_le_sum (f := fun j => w j * sqNorm T (v j))
      (fun j _ => mul_nonneg (hw j) (sqNorm_nn _ _)) (Finset.mem_univ i)
  change rootNorm T (v i) ≤ 4*t
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have b := (mul_le_mul_of_nonneg_right wi (sqNorm_nn T (v i))).trans (rem.trans dr)
  linarith only [b]

#print axioms rowTest_compatible
#print axioms Minima.experiment
#print axioms row_cover
#print axioms Minima.component

end ConcreteF.TriEnergy.Tree
