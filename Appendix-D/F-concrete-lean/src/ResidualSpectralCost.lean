import ResidualNeed
import CRTLatticePlanData

/-!
# Paying for all stages of the horizontal experiment

The choice of the mesh and the lifts uses only the initial data and
the preceding center. The precision of the final ratio tests may
depend on the depth of the resulting scalar samples. A single extra
application of E suffices for those tests.
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4600
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {S : Places} {U : Type} [Fintype U] {t : ℝ} {pl : Lengths (↥S) t}
    {C d n e j A : ℕ}

theorem PlanCaps.need (p : PlanCaps pl U C) (big : primeP ≤ C)
    (size : S.card ≤ C) (prec : n ≤ C) (hj : j < pl.stages) :
    precisionAt pl U n j ≤ E C :=
  need_bound big size p.generators (hj.trans_le p.stages) (p.total j hj)
    (p.radial j hj) p.N prec

theorem PlanCaps.before (p : PlanCaps pl U C) (big : primeP ≤ C)
    (size : S.card ≤ C) (prec : n ≤ C) (input : d ≤ C) :
    beforeLift pl U n d ≤ E (E C) := by
  have high := budget100 (big.trans (E.grows C))
  have low := primeP_prime.two_le.trans (big.trans (E.grows C))
  have x := Within.start low (Nat.le_refl _)
  have one := Within.start low (show 1 ≤ E C by omega)
  have start := x.weaken (input.trans (E.grows _))
  have card := x.weaken (size.trans (E.grows _))
  have fine := x.weaken (prec.trans (E.grows _))
  have m : (Finset.range pl.stages).sup (precisionAt pl U n) ≤ E C :=
    Finset.sup_le fun _ h => p.need big size prec (Finset.mem_range.mp h)
  exact ((((start.add one).add card).add fine).add (one.add (x.weaken m))).pay
    (Nat.le_trans (by decide) high)

def five (C : ℕ) := E (E (E (E (E C))))

theorem five_ge (C : ℕ) : E (E C) ≤ five C :=
  (E.grows _).trans ((E.grows _).trans (E.grows _))

theorem five_paid (K : Size) (big : primeP ≤ C) : five C ≤ H 0 K C := by
  have h : C ≤ tick K C 0 := le_rfl
  have a := tick_step (tick_step (tick_step (tick_step (tick_step h))))
  exact a.trans (tick_mono K C ((show 5 ≤ C by have := budget100 big; omega).trans
    ((E.grows _).trans (Nat.le_succ _))))

theorem PlanCaps.words (p : PlanCaps pl U C) (hd : primeP ≤ d)
    (prec : n ≤ C) (input : d ≤ C) (hj : j < pl.stages) :
    (wordSize pl U d n j)^4 ≤ five C :=
  (depth_charge pl hd input prec (depth_bound pl (hd.trans input) p.generators
    (hj.trans_le p.stages) (p.total j hj) (p.radial j hj) p.N input)).trans (five_ge _)

theorem PlanCaps.depth (p : PlanCaps pl U e) (big : primeP ≤ e)
    (size : S.card ≤ e) (hd : d ≤ e) (hj : j < pl.stages) :
    depthAt pl U e d j ≤ E e := by
  have high := budget100 big
  have low := primeP_prime.two_le.trans big
  have x := Within.start low (Nat.le_refl e)
  have one := Within.start low (show 1 ≤ e by omega)
  have two := Within.start low low
  have three := Within.start low (show 3 ≤ e by omega)
  have four := Within.start low (show 4 ≤ e by omega)
  have card : Fintype.card ↥S ≤ e := (Fintype.card_coe S).trans_le size
  have amp := ((x.weaken hd).add (x.weaken (p.total j hj))).add
    ((x.weaken (Nat.le_trans hj p.stages)).mul ((x.weaken p.generators).add three))
  have exp := (x.weaken (p.radial j hj)).mul (three.mul (x.weaken p.N))
  have lead := ((amp.add exp).add four).add (x.weaken card)
  rw [depthAt]
  rcases max_choice (e+2) (leadDepth (↥S) U pl.lengths (j+1) (pl.radial j) pl.N d) with h|h
  · rw [h]
    exact ((x.add two).add one).pay (Nat.le_trans (by decide) high)
  rw [h]
  exact (lead.add one).pay (Nat.le_trans (by decide) high)

theorem PlanCaps.requests (p : PlanCaps pl U C) (big : primeP ≤ C)
    (size : S.card ≤ C) (prec : n ≤ C) (input : d ≤ C) (cost : five C ≤ e) :
    requestDepth pl U n d e ≤ E e := by
  have bound := (E.grows C).trans ((E.grows _).trans ((five_ge _).trans cost))
  have cap : liftAt (beforeLift pl U n d) ≤ e :=
    (E.mono (E.mono (E.mono (p.before big size prec input)))).trans cost
  exact max_le (E.mono cap) (Finset.sup_le fun _ h =>
    (p.mono bound).depth (big.trans bound) (size.trans bound) cap (Finset.mem_range.mp h))

#print axioms PlanCaps.requests
#print axioms PlanCaps.words
#print axioms five_paid
end ConcreteF.TriEnergy.Residual.FixedField
