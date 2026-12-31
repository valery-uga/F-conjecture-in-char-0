import LocalHesseJoint
import FROddJoint

/-!
# The incompatible estimates on a common list

This module combines the quotient-ring estimates for the original and
normalized frames. The input controls motions and the number of first
residues of passing poles. No hypothesis of independent residues after
choosing one of the triples is made. The estimates are summed first.
-/

open scoped Classical BigOperators
open RationalSections RationalSections.Rooted
noncomputable section
namespace ConcreteF.Final

variable {I V O k : Type*} [Fintype I] [Fintype V] [DecidableEq V] [CommRing O] [Field k]
    {R Z : V → Type*} [∀ v, CommRing (R v)] [∀ v, Fintype (R v)]
    [∀ v, Nontrivial (R v)] [∀ v, CommRing (Z v)] [∀ v, Nontrivial (Z v)]
    {G : QuotientLift O k (∀ v, R v)} {L : ∀ v, QuotientLift O k (R v)}
    {w : k} {d : ℕ} {S : Finset (RatFunc k)}
    {wt : I → ℝ} {W : V → I → ℝ} {χ : I → RatFunc k → Fin 4} {e : V → ℝ}

def marksOf (G : QuotientLift O k (∀ v, R v))
    (L : ∀ v, QuotientLift O k (R v)) (z : O)
    (a : JointDraw (fun v => (L v).red z)) : Hesse → RatFunc k :=
  liftedLabels G z (fun v => (a v).val)

def oddScore (G : QuotientLift O k (∀ v, R v)) (L : ∀ v, QuotientLift O k (R v))
    (z : O) (W : V → I → ℝ) (χ : I → RatFunc k → Fin 4)
    (a : JointDraw (fun v => (L v).red z)) : ℝ :=
  ∑ v, mass (W v) (fun i => Blocks.parity (χ i ∘ marksOf G L z a))

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (R v)] [∀ v, Nontrivial (R v)] in
theorem quotient_root {z : O} (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (L' : QuotientLift O k (R v)) :
    (L'.red z)^2 + L'.red z + 1 = 0 := by
  have a : z^2 + z + 1 = 0 := by
    apply G.inj
    rw [map_add,map_add,map_pow,map_one,map_zero]
    apply (mul_eq_zero.mp (show (G.emb z-1)*((G.emb z)^2+G.emb z+1) = 0 by
      linear_combination hz)).resolve_left
    exact sub_ne_zero.mpr ne
  simpa only [map_add,map_pow,map_one,map_zero] using congrArg L'.red a

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Joint
variable (j : Joint G L w d S wt χ W e) {z : O}
include j

/-- The complete estimate for the chosen product of retained matrices. -/
theorem common_mean
    (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (ez : RatFunc.C (G.emb z) ∈ opSet w d)
    (mov : ∀ v, (L v).FractionMovement w (d+5) (W v) χ (e v))
    (se : ∑ v, e v ≤ 1/2^900) (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816)
    (π : ∀ v, R v →+* Z v)
    (p : V → I → ℝ) (exc : V → I → Prop)
    (pass : V → TripleIndex → I → JointDraw (fun v => (L v).red z) → Prop)
    (nn : ∀ v i, 0 ≤ p v i) (total : (∑ v, ∑ i, p v i) ≤ 1)
    (hexc : (∑ v, mass (p v) (exc v)) ≤ 198/(2^24:ℝ))
    (cap : ∀ v i, 0 < p v i → ¬exc v i →
      ∃ T : Finset (Z v), (T.card : ℝ) ≤ 2^24 ∧
        ∀ t a, pass v t i a →
          (L v).firstResidue (π v) (globalPole G z t (fun u => (a u).val)) ∈ T) :
    (𝔼 a, (oddScore G L z W χ a + poleScore p pass a)) < 43/100 := by
  have zq : ∀ v, ((L v).red z)^2 + (L v).red z + 1 = 0 :=
    fun v => quotient_root hz ne (L v)
  have nb := joint_nonempty (ζ := fun v => (L v).red z) zq hr
  have first := j.regular_global hz ne ez mov se hr
    (fun (a : JointDraw (fun v => (L v).red z)) v => (a v).val)
    (fun a v => (a v).property) (jointDrawLaw zq hr)
  have second := pole_aggregate
    (global_pole_control j.same j.red zq hr π p exc pass nn total hexc cap)
  rw [Finset.expect_add_distrib]
  exact (add_lt_add_of_le_of_lt first second).trans (by norm_num)

/-- Even the weaker requirement of covering three units at every
placement is impossible. The displayed equality of mass four is proved
here on the same placement where the coverage fails. -/
theorem common_miss [Nonempty V]
    (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (ez : RatFunc.C (G.emb z) ∈ opSet w d)
    (mov : ∀ v, (L v).FractionMovement w (d+5) (W v) χ (e v))
    (se : ∑ v, e v ≤ 1/2^900) (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816)
    (π : ∀ v, R v →+* Z v)
    (p : V → I → ℝ) (exc : V → I → Prop)
    (pass : V → TripleIndex → I → JointDraw (fun v => (L v).red z) → Prop)
    (nn : ∀ v i, 0 ≤ p v i) (total : (∑ v, ∑ i, p v i) ≤ 1)
    (hexc : (∑ v, mass (p v) (exc v)) ≤ 198/(2^24:ℝ))
    (cap : ∀ v i, 0 < p v i → ¬exc v i →
      ∃ T : Finset (Z v), (T.card : ℝ) ≤ 2^24 ∧
        ∀ t a, pass v t i a →
          (L v).firstResidue (π v) (globalPole G z t (fun u => (a u).val)) ∈ T) :
    ∃ a, mass wt (fun i => Blocks.parity (χ i ∘ marksOf G L z a)) = 4 ∧
        oddScore G L z W χ a + poleScore p pass a < 43/100 := by
  have hu := j.common_mean hz ne ez mov se hr π p exc pass nn total hexc cap
  have nb := joint_nonempty (ζ := fun v => (L v).red z)
    (fun v => quotient_root hz ne (L v)) hr
  obtain ⟨v⟩ := ‹Nonempty V›
  have eq (a : JointDraw (fun v => (L v).red z)) :
      mass wt (fun i => Blocks.parity (χ i ∘ marksOf G L z a)) = 4 :=
    j.lifted_odd hz ne ez (m := fun u => (a u).val) (a v).property
  by_contra! hn
  apply hu.not_ge
  have lower := expect_mono (fun a => hn a (eq a))
  rw [Fintype.expect_const] at lower
  exact lower

end Joint
#print axioms Joint.common_mean
#print axioms Joint.common_miss
end ConcreteF.Final
