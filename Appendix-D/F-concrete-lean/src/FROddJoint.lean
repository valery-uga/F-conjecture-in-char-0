import FROddCRT
import FROddLift
import LocalEightAggregate

/-!
# The regular term on global Hesse placements

Each local chart is equipped with one family of weighted colorings.
For every tuple of retained local matrices we construct the global
labels. On these exact labels the odd-event identity is 4. On the
regular pieces the expected contribution is at most 0.42 plus nine
times the chosen summed movement tolerance.
-/
open scoped Classical BigOperators
open RationalSections RationalSections.LabelHeight RationalSections.Rooted
open RationalSections.Localization
noncomputable section
namespace ConcreteF.Final

variable {I V O k A : Type*} [Fintype I] [Fintype V] [CommRing O] [Field k]
    {R : V → Type*} [∀ v, CommRing (R v)]
    {G : QuotientLift O k (∀ v, R v)} {L : ∀ v, QuotientLift O k (R v)}
    {w : k} {d : ℕ} {S : Finset (RatFunc k)}
    {wt : I → ℝ} {W : V → I → ℝ} {χ : I → RatFunc k → Fin 4} {e : V → ℝ}

/-- The global sections defined before looking at the colors. -/
def liftedLabels (G : QuotientLift O k (∀ v, R v)) (z : O) (m : ∀ v, Mat3 (R v)) :
    Hesse → RatFunc k := drawLabels (G.emb z) (G.emb.mapMatrix (liftMatrix G m))

namespace Joint

variable (j : Joint G L w d S wt χ W e) {z : O}

include j

theorem liftMatrix_red (m : ∀ v, Mat3 (R v)) (v : V) :
    (L v).red.mapMatrix (liftMatrix G m) = m v :=
  ConcreteF.Final.liftMatrix_red j.red m v

theorem lifted_mem (ez : RatFunc.C (G.emb z) ∈ opSet w d) (m : ∀ v, Mat3 (R v)) (i : Hesse) :
    liftedLabels G z m i ∈ S :=
  j.size (draw_mem_ops (M := G.emb.mapMatrix (liftMatrix G m)) ez
    (liftMatrix_small j.global_small m) i)

theorem positive_on_piece {v : V} {i : I} (hi : 0 < W v i) : 0 < wt i :=
  hi.trans_le ((Finset.single_le_sum (f := fun a => W a i)
    (fun a _ => j.pieces a i) (Finset.mem_univ v)).trans (j.under i))

variable [∀ v, Nontrivial (R v)]

theorem lifted_odd (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (ez : RatFunc.C (G.emb z) ∈ opSet w d) {m : ∀ v, Mat3 (R v)}
    {v : V} (hm : retained ((L v).red z) (m v)) :
    mass wt (fun i => Blocks.parity (χ i ∘ liftedLabels G z m)) = 4 :=
  array_draw_odd j.law j.nonneg hz ne (liftMatrix_retained j.same j.red hm)
    (j.lifted_mem ez m)

theorem lifted_rule (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (ez : RatFunc.C (G.emb z) ∈ opSet w d) {m : ∀ v, Mat3 (R v)}
    {v : V} (hm : retained ((L v).red z) (m v))
    (i : I) (hi : 0 < W v i) :
    HesseLineRule (χ i ∘ liftedLabels G z m) :=
  j.law.draw_line_rule j.nonneg hz ne (liftMatrix_retained j.same j.red hm)
    (j.lifted_mem ez m) i (j.positive_on_piece hi)

theorem lifted_move (ez : RatFunc.C (G.emb z) ∈ opSet w d)
    {m : ∀ v, Mat3 (R v)} {v : V} (hm : retained ((L v).red z) (m v))
    (mov : (L v).FractionMovement w (d+5) (W v) χ (e v)) (l : Hesse) :
    mass (W v) (fun i => χ i (liftedLabels G z m l) ≠
      (L v).colors (χ i) (drawPt ((L v).red z) (m v) l)) ≤ e v := by
  have h := drawPt_mem_ops (M := G.emb.mapMatrix (liftMatrix G m)) ez
    (liftMatrix_small j.global_small m) l
  have f := mov _ _ h.1 h.2 (liftMatrix_reduces j.same j.red hm l)
  simpa only [liftedLabels,drawLabels_eq,lin,QuotientLift.colors,Function.comp_apply,ne_comm] using f

theorem odd_transfer (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (ez : RatFunc.C (G.emb z) ∈ opSet w d)
    (mov : ∀ v, (L v).FractionMovement w (d+5) (W v) χ (e v))
    (M : A → ∀ v, Mat3 (R v)) (hm : ∀ a v, retained ((L v).red z) (M a v)) (a : A) :
    (∑ v, mass (W v) (fun i => Blocks.parity (χ i ∘ liftedLabels G z (M a)))) ≤
      (∑ v, mass (W v) (fun i => oddGood ((L v).colors (χ i))
        (drawPt ((L v).red z) (M a v)))) + 9 * ∑ v, e v :=
  ConcreteF.Final.odd_transfer W j.pieces χ (fun a => liftedLabels G z (M a))
    (fun v a => drawPt ((L v).red z) (M a v)) (fun v i => (L v).colors (χ i))
    (fun b v => j.lifted_rule hz ne ez (hm b v))
    (fun b l => Finset.sum_le_sum fun v _ => j.lifted_move ez (hm b v) (mov v) l) a

variable [Fintype A] [Nonempty A] [∀ v, Fintype (R v)]

set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

theorem regular_global (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (ez : RatFunc.C (G.emb z) ∈ opSet w d)
    (mov : ∀ v, (L v).FractionMovement w (d+5) (W v) χ (e v))
    (se : ∑ v, e v ≤ 1/2^900) (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816)
    (M : A → ∀ v, Mat3 (R v)) (hm : ∀ a v, retained ((L v).red z) (M a v))
    (law : ∀ v, DrawLaw (fun a => drawPt ((L v).red z) (M a v))) :
    (𝔼 a, ∑ v, mass (W v) (fun i =>
      Blocks.parity (χ i ∘ liftedLabels G z (M a)))) ≤
      42/100 + 9*(1/2^900) := by
  refine (expect_mono (j.odd_transfer hz ne ez mov M hm)).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add (j.regular se hr _ law) (mul_le_mul_of_nonneg_left se (by norm_num))

end Joint

#print axioms Joint.lifted_odd
#print axioms Joint.lifted_rule
#print axioms Joint.odd_transfer
#print axioms Joint.regular_global

end ConcreteF.Final
