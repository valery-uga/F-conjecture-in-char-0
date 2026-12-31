import ResidualWindow

/-!
# Elementary estimates for the complete list of power words

The demand on the preceding stage of an amplitude word triples at
each step. The explicit closed bound therefore uses a single power
of three. This estimate avoids a new hierarchy level for the stage
counter.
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
set_option maxHeartbeats 1000000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {U : Type} [Fintype U] {C n d e j M N a b c : ℕ} {L : ℕ → ℕ}

theorem prodNeed_le (ac : a ≤ c) (bn : b ≤ n) :
    prodNeed a b ≤ prodNeed c n :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ ac)) bn

theorem prodNeed_ge (a b : ℕ) : b ≤ prodNeed a b :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos _))

theorem ampNeed_le (letters : Fintype.card U ≤ C) (total : ∑ i ∈ Finset.range j, L i ≤ C)
    (n : ℕ) :
    ampNeed U L j n ≤ prodNeed C (prodNeed C (3*(3*(3^j*n)))) := by
  induction j generalizing n with
  | zero =>
    rw [ampNeed,pow_zero,one_mul]
    exact (show n ≤ 3*(3*n) by omega).trans ((prodNeed_ge _ _).trans (prodNeed_ge _ _))
  | succ j ih =>
    rw [Finset.sum_range_succ] at total
    rw [ampNeed,pow_succ,mul_assoc (3^j) 3 n]
    refine max_le ?_ (ih ((Nat.le_add_right _ _).trans total) (3*n))
    have le : n ≤ 3^j * (3*n) :=
      (by omega : n ≤ 3*n).trans (Nat.le_mul_of_pos_left _ (by positivity))
    exact prodNeed_le ((Nat.le_add_left _ _).trans total)
      (prodNeed_le letters (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 3 le)))

theorem need_bound {S : Places} (big : primeP ≤ C) (size : S.card ≤ C)
    (letters : Fintype.card U ≤ C) (stage : j ≤ C)
    (total : ∑ i ∈ Finset.range j, L i ≤ C)
    (rad : M ≤ C) (num : N ≤ C) (prec : n ≤ C) :
    leadNeed S U L j M N n ≤ E C := by
  have high := budget100 big
  have low := primeP_prime.two_le.trans big
  have x := Within.start low (Nat.le_refl C)
  have one := Within.start low (show 1 ≤ C by omega)
  have three := Within.start low (show 3 ≤ C by omega)
  have hundred := Within.start low high
  have letters' := hundred.mul (x.add one)
  have base := (hundred.mul ((Within.start low size).add one)).mul (x.weaken prec)
  have a := three.mul (three.mul base)
  have p := (three.pow (x.weaken stage)).mul a
  have value := letters'.mul (letters'.mul (three.mul (three.mul p)))
  have r := (x.weaken rad).mul (three.mul (x.weaken num))
  have other := (hundred.mul (r.add one)).mul (three.mul a)
  exact max_le ((ampNeed_le letters total _).trans
    (value.pay (Nat.le_trans (by decide) high))) (other.pay (Nat.le_trans (by decide) high))

theorem depth_bound {S : Places} {t : ℝ} (pl : Lengths (↥S) t)
    (big : primeP ≤ C) (letters : Fintype.card U ≤ C) (stage : j+1 ≤ C)
    (total : ∑ i ∈ Finset.range (j+1), pl.lengths i ≤ C)
    (rad : pl.radial j ≤ C) (num : pl.N ≤ C) (small : d ≤ C) :
    wordDepth pl U d j ≤ E C := by
  have high := budget100 big
  have low := primeP_prime.two_le.trans big
  have x := Within.start low (Nat.le_refl C)
  have one := Within.start low (show 1 ≤ C by omega)
  have three := Within.start low (show 3 ≤ C by omega)
  have amp := ((x.weaken small).add (x.weaken total)).add
    ((x.weaken stage).mul ((x.weaken letters).add three))
  have exp := (x.weaken rad).mul (three.mul (x.weaken num))
  exact ((amp.add exp).add one).pay (Nat.le_trans (by decide) high)

theorem depth_charge {S : Places} {t : ℝ} (pl : Lengths (↥S) t)
    (hd : primeP ≤ d) (small : d ≤ C) (prec : n ≤ C)
    (word : wordDepth pl U d j ≤ E C) :
    (wordSize pl U d n j)^4 ≤ E (E C) := by
  have big := hd.trans (small.trans (E.grows C))
  have high := budget100 big
  have low := primeP_prime.two_le.trans big
  have p := (scalarWithin (hd.trans (word_ge _ _ _ _)) word)
  have le : wordSize pl U d n j ≤ ExplicitCurve.P (E C) := by
    have old := ExplicitCurve.P.grows (E C)
    exact max_le (big.trans old) (max_le ((prec.trans (E.grows C)).trans old) p.le)
  exact ((Within.single low le).pow (Within.start low (show 4 ≤ E C by omega))).pay
    (Nat.le_trans (by decide) high)

#print axioms need_bound
#print axioms depth_charge
end ConcreteF.TriEnergy.Residual.FixedField
