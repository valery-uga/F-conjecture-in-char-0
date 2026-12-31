import VecTreeOffsets
import VecMaskProduct

/-!
# Leading exponents in the two arithmetic experiments

A radial sample consists of its tuple of levels and one independent
amplitude index at each place. The lifted ratio uses an inverse sign
when the anchor supplies the denominator, and a sign when it supplies
the numerator. The exact choice on ties is immaterial in the comparison
with field elements. It makes the two order laws exact on all samples.
-/

open scoped Classical BigOperators
open ConcreteF.Final
open ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {S A B k : Type*} [Fintype S] [Fintype A] [Fintype B] [Field k]
    {N : ℕ} {q : S → A → ℝ} {x : S → A → kˣ} {p : B → ℝ}

abbrev Targets (B S A : Type*) := B × (S → A)

def separated (rank : S → B → Fin (3*N)) (a b c : B) : Prop :=
  ∀ v, rank v a ≠ rank v b ∧ rank v a ≠ rank v c ∧ rank v b ≠ rank v c

def whichTwo (a b c : Fin (3*N)) : Fin 3 :=
  if a < b then if a < c then 0 else 1 else 2

def extra (sign r : kˣ) (M : ℕ) (a b c : Fin (3*N)) : kˣ :=
  if a < b then
    if a < c then r^(M*b.val) * (r^(M*c.val))⁻¹
    else sign⁻¹ * (r^(M*b.val) * (r^(M*a.val))⁻¹)
  else sign * (r^(M*a.val) * (r^(M*c.val))⁻¹)

def lead (rank : S → B → Fin (3*N)) (x : S → A → kˣ) (sign r : S → kˣ)
    (M : ℕ) (a b c : Targets B S A) : kˣ :=
  ratioMany x (mask rank a.1 b.1 c.1)
    (fun v => whichTwo (rank v a.1) (rank v b.1) (rank v c.1))
    (fun v => extra (sign v) (r v) M (rank v a.1) (rank v b.1) (rank v c.1))
    a.2 b.2 c.2

def targetLaw (p : B → ℝ) (q : S → A → ℝ) := tensor p (prodLaw q)

theorem target_tie (rank : S → B → Fin (3*N)) (pq : ∀ v, IsLaw (q v)) :
    av (targetLaw p q) (targetLaw p q) (targetLaw p q)
      (fun a b c => flag (¬separated rank a.1 b.1 c.1)) =
    av p p p (fun a b c => flag (¬separated rank a b c)) := by
  rw [targetLaw,tensor_av]
  simp only [av,(prodLaw_law pq).const]

variable {T : Table k} {b : Vectors T (Fin 2)}

def offsetDrift (T : Table k) (b : Vectors T (Fin 2))
    (q : S → A → ℝ) (x : S → A → kˣ)
    (sign r : S → kˣ) (M N : ℕ) (δ : ℝ) : Prop :=
  ∀ i v, ∀ a h c : Fin (3*N),
    let D := pairAction k i
    let y := applyOp T D (Spectral.R (q v) (x v)) (b i)
    rootNorm T (shift T (D (extra (sign v) (r v) M a h c)) y - y) ≤ δ

def localForm (T : Table k) (b : Vectors T (Fin 2)) (q : S → A → ℝ)
    (x : S → A → kˣ) (L : Finset S) : ℝ :=
  wgt pairWeight (fun i => pair T (applyOp T (pairAction k i) (K q x L) (b i)) (b i))

variable {sign r : S → kˣ} {M : ℕ} {δ : ℝ}

set_option maxHeartbeats 650000 in
theorem target_cost (rank : S → B → Fin (3*N))
    (hp : IsLaw p) (pq : ∀ v, IsLaw (q v))
    (hb : ∀ i, FiniteVec T (b i)) (size : ∀ i, rootNorm T (b i) ≤ 1)
    (hd : 0 ≤ δ) (ok : offsetDrift T b q x sign r M N δ) :
    |targetMean T b (targetLaw p q) (lead rank x sign r M) -
      av p p p (fun a g c => localForm T b q x (mask rank a g c))| ≤ Fintype.card S * δ := by
  rw [targetMean,targetLaw,tensor_av]
  refine (abs_av_diff hp _ _).trans ?_
  apply hp.le
  intro a
  apply hp.le
  intro g
  apply hp.le
  intro c
  exact many_operator_mean (D := pairAction k) (b := b)
    pairWeight_law pq x (mask rank a g c)
    (fun v => whichTwo (rank v a) (rank v g) (rank v c))
    (fun v => extra (sign v) (r v) M (rank v a) (rank v g) (rank v c))
    hb size hd (fun i v _ => ok i v (rank v a) (rank v g) (rank v c))

def commonForm (T : Table k) (b : Vectors T (Fin 2)) (q : S → A → ℝ)
    (x : S → A → kˣ) : ℝ :=
  wgt pairWeight (fun i => Qsame T (pairAction k i) q x (b i))

def separateForm (T : Table k) (b : Vectors T (Fin 2)) (q : S → A → ℝ)
    (x : S → A → kˣ) : ℝ :=
  wgt pairWeight (fun i => Qind T (pairAction k i) q x (b i))

theorem commonForm_eq (T : Table k) (b : Vectors T (Fin 2)) (q : S → A → ℝ)
    (x : S → A → kˣ) :
    (1/3:ℝ)*localForm T b q x Finset.univ + 2/3*localForm T b q x ∅ =
      commonForm T b q x := by
  have e : K q x Finset.univ = 1 := by simp [K]
  simp only [commonForm,localForm,e,apply_one,Qsame,wgt_add,mul_wgt]

theorem separateForm_eq (T : Table k) (b : Vectors T (Fin 2)) (q : S → A → ℝ)
    (x : S → A → kˣ) :
    (∑ L : Finset S, (1/3:ℝ)^L.card * (2/3:ℝ)^(Fintype.card S - L.card) *
      localForm T b q x L) = separateForm T b q x := by
  simp only [separateForm,localForm,Qind,wgt_sum,mul_wgt]

theorem common_cost (n : 0 < N) (pq : ∀ v, IsLaw (q v)) (hb : ∀ i, FiniteVec T (b i))
    (size : ∀ i, rootNorm T (b i) ≤ 1) (hd : 0 ≤ δ) (ok : offsetDrift T b q x sign r M N δ) :
    |targetMean T b (targetLaw (commonLevels N) q)
      (lead (fun _ a => a) x sign r M) - commonForm T b q x| ≤ Fintype.card S * δ := by
  have u := target_cost (fun (_ : S) (a : Fin (3*N)) => a) (commonLevels_law n) pq hb size hd ok
  rw [mask_common S n (localForm T b q x),commonForm_eq] at u
  exact u

theorem separate_cost (n : 0 < N) (pq : ∀ v, IsLaw (q v)) (hb : ∀ i, FiniteVec T (b i))
    (size : ∀ i, rootNorm T (b i) ≤ 1) (hd : 0 ≤ δ) (ok : offsetDrift T b q x sign r M N δ) :
    |targetMean T b (targetLaw (separateLevels S N) q)
      (lead (fun v a => a v) x sign r M) - separateForm T b q x| ≤ Fintype.card S * δ := by
  have u := target_cost (fun (v : S) (a : S → Fin (3*N)) => a v)
    (separateLevels_law S n) pq hb size hd ok
  rw [mask_independent S n (localForm T b q x),separateForm_eq] at u
  exact u

#print axioms target_cost
#print axioms common_cost
#print axioms separate_cost
end ConcreteF.TriEnergy.Tree
