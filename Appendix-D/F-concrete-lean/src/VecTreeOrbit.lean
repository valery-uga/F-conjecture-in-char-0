import VecTreeDefs
import VecBasic

/-!
# Averages on the table and transport between finite hulls

The same probability vector acts on all coordinates, although the
underlying table motions may depend on the coordinate. The tests are
ordinary group elements. A zero scalar that occurs in an energy is
handled separately as a zero operator.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k : Type*} [Field k] (T : Table k)
variable {I G : Type*} [Group G] (D : I → G →* Posn k)

abbrev Vectors (T : Table k) (I : Type*) := I → T.Point → ℝ

def move (x : G) (f : Vectors T I) : Vectors T I := fun i => shift T (D i x) (f i)

theorem move_one (f : Vectors T I) : move T D 1 f = f := by
  funext i
  rw [move,map_one,shift_one]

theorem move_mul (x y : G) (f : Vectors T I) :
    move T D (x*y) f = move T D x (move T D y f) := by
  funext i
  simp only [move,map_mul,shift_mul]

theorem move_sub (x : G) (f h : Vectors T I) :
    move T D x (f-h) = move T D x f - move T D x h := rfl

theorem move_finite {f : Vectors T I} (hf : ∀ i, FiniteVec T (f i)) (x : G) (i : I) :
    FiniteVec T (move T D x f i) := (hf i).shift _

variable {A B : Type*} [Fintype A] [Fintype B]

def average (q : A → ℝ) (x : A → G) (f : Vectors T I) : Vectors T I :=
  familyMix T q fun a => move T D (x a) f

def backward (q : A → ℝ) (x : A → G) (f : Vectors T I) : Vectors T I :=
  average T D q (fun a => (x a)⁻¹) f

theorem average_finite {f : Vectors T I} (hf : ∀ i, FiniteVec T (f i))
    (q : A → ℝ) (x : A → G) (i : I) :
    FiniteVec T (average T D q x f i) :=
  finiteVec_mix T q (fun a => move_finite T D hf (x a) i)

theorem backward_finite {f : Vectors T I} (hf : ∀ i, FiniteVec T (f i))
    (q : A → ℝ) (x : A → G) (i : I) :
    FiniteVec T (backward T D q x f i) :=
  average_finite T D hf q (fun a => (x a)⁻¹) i

theorem average_translate (q : A → ℝ) (x : A → G) (f : Vectors T I) (z : G) :
    move T D z (average T D q x f) =
      average T D q (fun a => z * x a) f := by
  unfold average
  simp only [move_mul]
  rfl

theorem average_transfer (q : A → ℝ) (x : A → G) (f : Vectors T I)
    (y : B → G) (e : A → B) (he : ∀ a, y (e a) = x a) :
    average T D (transfer q e) y f = average T D q x f := by
  funext i p
  refine (transfer_wgt q e (fun b => move T D (y b) f i p)).trans ?_
  exact wgt_congr q fun a => by simp only [Function.comp_apply,he]

theorem average_point (x : A → G) (a : A) (f : Vectors T I) :
    average T D (atPoint a) x f = move T D (x a) f := by
  funext i p
  exact atPoint_wgt a (fun b => move T D (x b) f i p)

theorem average_nonnegative {q : A → ℝ} (hq : IsLaw q) (x : A → G)
    {f : Vectors T I} (hf : 0 ≤ f) : 0 ≤ average T D q x f := by
  intro i p
  exact wgt_nn hq.nn (fun a => shift_nonneg T (D i (x a)) (hf i) p)

theorem average_mono {q : A → ℝ} (hq : IsLaw q) (x : A → G)
    {f h : Vectors T I} (le : f ≤ h) : average T D q x f ≤ average T D q x h := by
  intro i p
  exact wgt_mono hq.nn (fun a => shift_mono T (D i (x a)) (le i) p)

theorem average_sub (q : A → ℝ) (x : A → G) (f h : Vectors T I) :
    average T D q x (f-h) = average T D q x f - average T D q x h := by
  funext i p
  simp only [average,familyMix,mix,wgt,Pi.sub_apply,move_sub,mul_sub,Finset.sum_sub_distrib]

theorem average_diff {q : A → ℝ} (hq : IsLaw q) (x : A → G) (f h : Vectors T I) :
    average T D q x f - h = familyMix T q (fun a => move T D (x a) f - h) := by
  funext i p
  change wgt q (fun a => move T D (x a) f i p) - h i p =
    wgt q (fun a => move T D (x a) f i p - h i p)
  unfold wgt
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hq.total,one_mul]

variable [Fintype I]

theorem move_sq (w : I → ℝ) (x : G) (f : Vectors T I) :
    familySq T w (move T D x f) = familySq T w f := by
  simp only [familySq,move,sqNorm_shift]

theorem move_norm (w : I → ℝ) (x : G) (f : Vectors T I) :
    familyNorm T w (move T D x f) = familyNorm T w f := by
  rw [familyNorm,move_sq]; rfl

theorem move_inverse_norm (w : I → ℝ) (x : G) (f : Vectors T I) :
    familyNorm T w (move T D x⁻¹ f - f) = familyNorm T w (f - move T D x f) := by
  rw [← move_norm T D w x (move T D x⁻¹ f - f),move_sub,← move_mul,mul_inv_cancel,move_one]

def minimumOn (w : I → ℝ) (f : Vectors T I) (L : Finset G)
    (q : ↥L → ℝ) : Prop :=
  IsLaw q ∧ ∀ p : ↥L → ℝ, IsLaw p →
    familySq T w (average T D p Subtype.val f - average T D q Subtype.val f) ≤
      familySq T w (average T D p Subtype.val f) -
        familySq T w (average T D q Subtype.val f)

theorem minimumOn.compare {T : Table k} {D : I → G →* Posn k} {w : I → ℝ} {f : Vectors T I}
    {L : Finset G} {q : ↥L → ℝ} (minim : minimumOn T D w f L q)
    {p : A → ℝ} (h : IsLaw p) (x : A → G) (hx : ∀ a, x a ∈ L) :
    familySq T w (average T D p x f - average T D q Subtype.val f) ≤
      familySq T w (average T D p x f) - familySq T w (average T D q Subtype.val f) := by
  let e : A → ↥L := fun a => ⟨x a, hx a⟩
  have result := minim.2 _ (transfer_law h e)
  rw [average_transfer T D p x f Subtype.val e (fun _ => rfl)] at result
  exact result

theorem minimumOn.identity {T : Table k} {D : I → G →* Posn k} {w : I → ℝ} {f : Vectors T I}
    {L : Finset G} {q : ↥L → ℝ} (minim : minimumOn T D w f L q) (one : 1 ∈ L) :
    familySq T w (f - average T D q Subtype.val f) ≤
      familySq T w f - familySq T w (average T D q Subtype.val f) := by
  have z := minim.2 _ (atPoint_law (⟨1,one⟩ : ↥L))
  rw [average_point,move_one] at z
  exact z

#print axioms average_transfer
#print axioms minimumOn.compare
#print axioms minimumOn.identity
end ConcreteF.TriEnergy.Tree
