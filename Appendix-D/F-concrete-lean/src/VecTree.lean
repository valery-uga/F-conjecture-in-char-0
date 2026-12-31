import VecTreeCompare
import VecBasicMin

/-!
# The finite selection and lower conclusions of Note F, sections 2 and 3

The only arithmetic input to the selection estimates is the statement
Arithmetic below. This is the norm estimate requested from Note E. Its
quantifiers do not assume the existence of any selected node, positive
cover, or near-invariant vector. The hull itself and the selection of
a common node for all subevents are proved here.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k : Type*} [Field k] {G I J N Q : Type*} [Group G] [Fintype I]
    {T : Table k} {D : I → G →* Posn k} {w : I → ℝ} {f : Vectors T I}
    {o : Offer G J} {t d : ℝ} {E : Q → Vectors T I → ℝ}

/-- A separate instance is used for each of the arithmetic experiments
at an internal node. The vector h and the probabilities p are quantified
after the list of possible energies E. -/
def Arithmetic (T : Table k) (D : I → G →* Posn k) (w : I → ℝ)
    (o : Offer G J) (t d : ℝ) (E : Q → Vectors T I → ℝ) : Prop :=
  ∀ h, (∀ i, FiniteVec T (h i)) → familySq T w h ≤ 1 →
  ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
    (∀ j, ∃ p : ↥(o.lists j) → ℝ, IsLaw p ∧
      familySq T w (average T D p Subtype.val h) ≤ σ) →
    ∃ q, E q h ≤ d * (σ + 60*t)

/-- A common stop for every requested energy experiment and subevent.
The tree data are selected first and the weights are selected last. -/
theorem selection (D : I → G →* Posn k) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, FiniteVec T (f i)) (size : familySq T w f ≤ 1)
    (ht : 0 < t) (offers : N → Offer G J)
    {L : Finset G} (tree : Reaches offers (levels t) L) :
    ∃ i, Nonempty (Minima T D w f (offers i) t) := by
  apply pick hw size _ ht offers tree
  intro S hS
  let _ : Nonempty ↥S := ⟨⟨1,hS⟩⟩
  exact family_minimum T w hw (fun x : ↥S => move T D x.val f)
    (fun x => move_finite T D hf x.val)

namespace Minima

variable (a : Minima T D w f o t) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, FiniteVec T (f i)) (size : familySq T w f ≤ 1)
    (ht : 0 < t) (hd : 0 ≤ d)
include hw hf size ht

/-- Equations (1) and (4) at the selected offer. -/
theorem moves :
    familyNorm T w (f-a.b) ≤ 1 ∧ familySq T w a.b ≤ familyPair T w a.b f ∧
    (∀ x ∈ o.tests, familyNorm T w (move T D x a.b - a.b) ≤ 2*t) ∧
    (∀ j, familyNorm T w (a.childAvg j - a.b) ≤ 2*t) ∧
    (∀ j, familyNorm T w (backward T D (a.q j) Subtype.val a.b - a.b) ≤ 2*t) ∧
    familyNorm T w (backward T D a.p Subtype.val a.b - a.b) ≤ 2*t :=
  ⟨norm_of_unit (a.residual_small hw size),a.inner hf,a.drift hw hf ht.le,
    a.child_close hw hf ht.le,a.child_adjoint hw hf ht.le,a.first_adjoint hw hf ht.le⟩

include hd

/-- Equation (2). The same a.p works for every positive subevent h. -/
theorem positive (arith : Arithmetic T D w o t d E) {h : Vectors T I}
    (pos : 0 ≤ h) (below : h ≤ f) :
    ∃ q, E q h ≤ d * (familyPair T w a.b h + 64*t) := by
  have hh : ∀ i, FiniteVec T (h i) := fun i => (hf i).of_zero fun y hy =>
    le_antisymm ((below i y).trans_eq hy) (pos i y)
  have hn := (family_sq_mono w hw hf hh pos below).trans size
  have hb : 0 ≤ a.b := average_nonnegative T D a.first.1 _ (pos.trans below)
  have nz := familyPair_nonneg T w hw hb pos
  let σ := min 1 (familyPair T w a.b h + 4*t)
  have sz : 0 ≤ σ := le_min zero_le_one (by positivity)
  have each (j : J) :
      ∃ p : ↥(o.lists j) → ℝ, IsLaw p ∧ familySq T w (average T D p Subtype.val h) ≤ σ :=
    ⟨a.q j,(a.child j).1,le_min ((average_sq D w hw (a.child j).1 _ hh).trans hn)
      (a.on_piece hw hf ht.le hh pos below hn j)⟩
  obtain ⟨q,hq⟩ := arith h hh hn σ sz (min_le_left _ _) each
  refine ⟨q,hq.trans (mul_le_mul_of_nonneg_left ?_ hd)⟩
  have e : σ ≤ familyPair T w a.b h + 4*t := min_le_right _ _
  linarith only [e]

/-- The residual estimate, with the error constant independent of the
number of laws produced by an arithmetic experiment. -/
theorem cancellation (small : t ≤ 1/1024) (arith : Arithmetic T D w o t d E) :
    ∃ q, E q (f-a.b) ≤ 61*d*t := by
  have hh : ∀ i, FiniteVec T ((f-a.b) i) := fun i => (hf i).sub (a.b_finite hf i)
  have h₁ : (4*t)^2 ≤ t := by nlinarith only [ht,small]
  have each (j : J) :
      ∃ p : ↥(o.lists j) → ℝ, IsLaw p ∧
        familySq T w (average T D p Subtype.val (f-a.b)) ≤ (4*t)^2 :=
    ⟨a.q j,(a.child j).1,sq_of_norm hw (a.residual hw hf ht.le j)⟩
  obtain ⟨q,hq⟩ := arith _ hh (a.residual_small hw size) _ (sq_nonneg _)
    (h₁.trans (by linarith only [small])) each
  refine ⟨q,hq.trans ?_⟩
  rw [show (61:ℝ)*d*t = d*(t+60*t) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) hd

/-- Equation (5), usable separately for every arithmetic experiment. -/
theorem comparison (small : t ≤ 1/1024) (arith : Arithmetic T D w o t d E)
    (compatible : ∀ q, Compatible T D w (E q)) :
    ∃ q, |E q f - E q a.b| ≤ (61*d+4)*t := by
  obtain ⟨q,hq⟩ := a.cancellation hw hf size ht hd small arith
  have b : |E q f - E q a.b| ≤
      E q (f-a.b) + 2*familyNorm T w (backward T D a.p Subtype.val a.b-a.b) :=
    (compatible q).compare _ a.p f hf size
  refine ⟨q,b.trans ?_⟩
  linarith only [hq,a.first_adjoint hw hf ht.le]

theorem lower (small : t ≤ 1/1024) (arith : Arithmetic T D w o t d E)
    (compatible : ∀ q, Compatible T D w (E q))
    {δ : ℝ} (large : ∀ q, δ ≤ E q f) :
    δ - (61*d+4)*t ≤ familySq T w a.b := by
  obtain ⟨q,hq⟩ := a.comparison hw hf size ht hd small arith compatible
  linarith only [(abs_le.mp hq).2,large q,(compatible q).bound _ (a.b_finite hf)]

end Minima

#print axioms selection
#print axioms Minima.moves
#print axioms Minima.positive
#print axioms Minima.cancellation
#print axioms Minima.comparison
#print axioms Minima.lower
end ConcreteF.TriEnergy.Tree
