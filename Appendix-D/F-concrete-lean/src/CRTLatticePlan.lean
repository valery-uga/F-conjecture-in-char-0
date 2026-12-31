import CRTLatticePlanLengths

/-!
# Uniform bound for the prescribed spectral plan

All local generators are included. Their number is bounded by the
cardinality of the field labels. The common parameter b pays for the
place list, reciprocal precision, generator depth and inverse tolerance.
Three applications of E bound the cumulative lengths and all radial
exponents. Two steps of the bottom transformer already cover this.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Spectral
open ConcreteF.TriEnergy.Tree.Lengths
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4700
set_option maxHeartbeats 1500000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {t : ℝ} {x d b : ℕ}

theorem plan_generators (high : primeP ≤ d) (le : d ≤ b) :
    Fintype.card (Gen d) ≤ E b := by
  refine (Fintype.card_coe (Signed.multipliers d)).trans_le ?_
  exact (short_list_card high (fun a => (mem_generators _).mp a.property)).trans (E.mono le)

theorem plan_radius (high : primeP ≤ d) (le : d ≤ b) :
    radiusCost (Gen d) (scalarBound (d+1)) ≤ E (E b) := by
  have lo := primeP_prime.two_le.trans (high.trans le)
  have bd : d+1 ≤ E b :=
    ((Within.start lo le).add (Within.start lo (Nat.le_trans (by decide : 1 ≤ 2) lo))).pay
      (Nat.le_trans (by decide) lo)
  have base := lo.trans (E.grows b)
  have two := Within.start base base
  have s := scalarWithin (high.trans (Nat.le_succ _)) bd
  have g := Within.start base (plan_generators high le)
  exact ((two.mul s).mul g).pay (Nat.le_trans (by decide)
    (budget100 (high.trans (le.trans (E.grows b)))))

theorem plan_caps_E (hp : primeP ≤ x) (ht : 0 < t) (tol : t⁻¹ ≤ x)
    (wide : E x ≤ d) (cap : d ≤ b) :
    PlanCaps (Spectral.plan (sites x) (Gen d) d (precision x) ht) (Gen d)
      (E (E (E b))) := by
  have xd := (E.grows _).trans wide
  have high := hp.trans xd
  have small := budget100 (high.trans cap)
  have sites_le : Fintype.card ↥(sites x) ≤ b :=
    (Fintype.card_coe _).trans_le ((sites_card hp).trans (wide.trans cap))
  have tol' := tol.trans (Nat.cast_le.mpr (xd.trans cap))
  obtain ⟨hn,hs,hu⟩ := PlanSize.stage_limits small sites_le ht tol'
  have one := E.grows (E b)
  have grow := one.trans (E.grows _)
  have hbase := small.trans ((E.grows b).trans one)
  have hC := ((precision_upper hp).trans (wide.trans cap)).trans ((E.grows b).trans one)
  have bound (j : ℕ) (hj : j < countStages ↥(sites x) t) :=
    PlanSize.exponent_price hbase (hn.trans one) (plan_radius high cap) hC
      (hu.trans one) (PlanSize.unit_bound _ tol') (hj.le.trans (hs.trans one))
  refine ⟨hn.trans grow,hs.trans grow,(plan_generators high cap).trans grow,
    fun j hj => (bound j hj).2,?_⟩
  intro j hj
  change (∑ i ∈ Finset.range (j+1),
    (exponents (countLevels ↥(sites x) t) (radiusCost (Gen d) (scalarBound (d+1)))
      (precision x) (unitRate ↥(sites x) t) i).1) ≤ _
  rw [← Lengths.total]
  exact (bound j hj).1

theorem plan_caps (hp : primeP ≤ x) (ht : 0 < t) (tol : t⁻¹ ≤ x)
    (wide : E x ≤ d) (cap : d ≤ b) :
    PlanCaps (Spectral.plan (sites x) (Gen d) d (precision x) ht) (Gen d)
      (H 0 ExplicitCurve.identity b) := by
  have two : E (E b) ≤ tick ExplicitCurve.identity b 1 :=
    tick_double ExplicitCurve.identity b 0
  exact (plan_caps_E hp ht tol wide cap).mono
    ((tick_step two).trans (tick_mono _ _ (two_le_count b)))

#print axioms plan_generators
#print axioms plan_radius
#print axioms plan_caps_E
#print axioms plan_caps
end ConcreteF.TriEnergy.Residual.FixedField
