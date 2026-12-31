import VecBasicJoint

/-!
# Combining individual probability laws by convolution

On commuting finite supports, the convolution of the individual choices
does at least as well on each vector as its own choice. The set of
possible products is constructed without knowing any of the weights.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Common

variable {k : Type*} [Field k] (T : Table k)
variable {A B I : Type*} [Fintype A] [Fintype B]

def productSet (S : Finset (Posn k)) : ℕ → Finset (Posn k)
  | 0 => {1}
  | n+1 => (productSet S n).image₂ (· * ·) S

theorem product_one {S : Finset (Posn k)} (one : 1 ∈ S) (n : ℕ) :
    1 ∈ productSet S n := by
  induction n with
  | zero => simp [productSet]
  | succ n ih => exact Finset.mem_image₂.mpr ⟨1,ih,1,one,mul_one _⟩

theorem product_commute {S : Finset (Posn k)} (h : ∀ a ∈ S, ∀ b ∈ S, Commute a b)
    {n : ℕ} {x : Posn k} (hx : x ∈ productSet S n) (a : Posn k) (ha : a ∈ S) :
    Commute x a := by
  induction n generalizing x with
  | zero =>
    rw [productSet, Finset.mem_singleton] at hx
    rw [hx]
    exact Commute.one_left _
  | succ n ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_image₂.mp hx
    exact (ih hu).mul_left (h _ hv _ ha)

def convIndex (S : Finset (Posn k)) (n : ℕ) :
    (↥(productSet S n) × ↥S) → ↥(productSet S (n+1)) :=
  fun x => ⟨x.1.val * x.2.val, Finset.mem_image₂.mpr ⟨_,x.1.property,_,x.2.property,rfl⟩⟩

def conv {S : Finset (Posn k)} {n : ℕ} (p : ↥(productSet S n) → ℝ)
    (q : ↥S → ℝ) : ↥(productSet S (n+1)) → ℝ :=
  Tree.transfer (fun x => p x.1 * q x.2) (convIndex S n)

theorem conv_law {S : Finset (Posn k)} {n : ℕ} {p : ↥(productSet S n) → ℝ}
    {q : ↥S → ℝ} (hp : IsLaw p) (hq : IsLaw q) : IsLaw (conv p q) := by
  apply Tree.transfer_law
  refine ⟨fun x => mul_nonneg (hp.nn _) (hq.nn _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hq.total, mul_one, hp.total]

theorem avg_transfer (p : A → ℝ) (L : A → B) (s : B → Posn k) (f : T.Point → ℝ) :
    avgShift T (Tree.transfer p L) s f =
      avgShift T p (fun a => s (L a)) f :=
  funext (fun i => Tree.transfer_wgt p L (fun b => shift T (s b) f i))

theorem avg_point (a : A) (s : A → Posn k) (f : T.Point → ℝ) :
    avgShift T (Tree.atPoint a) s f = shift T (s a) f :=
  funext (fun i => Tree.atPoint_wgt a (fun b => shift T (s b) f i))

theorem avg_conv {S : Finset (Posn k)} {n : ℕ} (p : ↥(productSet S n) → ℝ)
    (q : ↥S → ℝ) (f : T.Point → ℝ) :
    avgShift T (conv p q) Subtype.val f =
      avgShift T p Subtype.val (avgShift T q Subtype.val f) := by
  rw [conv, avg_transfer]
  funext i
  simp only [avgShift, mix, wgt, convIndex, shift_mul, shift_mix, Fintype.sum_prod_type,
    Finset.mul_sum, mul_assoc]

theorem avg_commute (p : A → ℝ) (q : B → ℝ) (s : A → Posn k) (t : B → Posn k)
    (comm : ∀ a b, Commute (s a) (t b)) (f : T.Point → ℝ) :
    avgShift T p s (avgShift T q t f) = avgShift T q t (avgShift T p s f) := by
  unfold avgShift
  simp only [shift_mix]
  rw [mix_comm T p q (fun a b => shift T (s a) (shift T (t b) f))]
  refine congrArg (mix T q) (funext fun b => congrArg (mix T p) (funext fun a => ?_))
  rw [← shift_mul, ← shift_mul, (comm a b).eq]

theorem sq_avg_le {p : A → ℝ} (hp : IsLaw p) (s : A → Posn k)
    {f : T.Point → ℝ} (hf : FiniteVec T f) :
    sqNorm T (avgShift T p s f) ≤ sqNorm T f := by
  refine (sqNorm_mix_le T hp (fun a => hf.shift (s a))).trans_eq ?_
  simp only [sqNorm_shift, hp.const]

theorem simultaneous (S : Finset (Posn k))
    (comm : ∀ a ∈ S, ∀ b ∈ S, Commute a b)
    (f : I → T.Point → ℝ) (hf : ∀ i, FiniteVec T (f i))
    (p : I → ↥S → ℝ) (hp : ∀ i, IsLaw (p i)) (D : Finset I) :
    ∃ q : ↥(productSet S D.card) → ℝ, IsLaw q ∧
      ∀ i ∈ D, sqNorm T (avgShift T q Subtype.val (f i)) ≤
        sqNorm T (avgShift T (p i) Subtype.val (f i)) := by
  induction D using Finset.induction_on with
  | empty =>
    let z : ↥(productSet S (∅ : Finset I).card) := ⟨1,by simp [productSet]⟩
    exact ⟨_,Tree.atPoint_law z,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i D hi ih =>
    obtain ⟨q,hq,small⟩ := ih
    rw [Finset.card_insert_of_notMem hi]
    refine ⟨_,conv_law hq (hp i),?_⟩
    intro j hj
    rw [avg_conv]
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact sq_avg_le T hq _ (finiteVec_avgShift T _ _ (hf _))
    rw [avg_commute T q (p i) Subtype.val Subtype.val
      (fun a b => product_commute comm a.property _ b.property)]
    exact (sq_avg_le T (hp i) _ (finiteVec_avgShift T _ _ (hf _))).trans (small j h)

#print axioms simultaneous
end ConcreteF.TriEnergy.Common
