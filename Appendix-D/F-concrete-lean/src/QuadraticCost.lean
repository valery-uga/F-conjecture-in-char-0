import QuadraticCount

/-!
# Cost of the multiplicative returns in terms of the first allowance

Fix δ at reciprocal scale v and use the level 1/(2 E(v)).
All the sample counts and the reciprocals of both motion tolerances
are paid for at E(E(v)). The test against a translation may come later.
-/
open scoped Classical
open ExplicitCurve (E P)
open ConcreteF.Child ConcreteF.CRT
open ConcreteF.Windows.Regular
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def quadLevel (v : ℕ) := (E v:ℝ)⁻¹/2

variable {v t k : ℕ} {δ : ℝ}

theorem quad_rates (big : primeP ≤ v) (dp : (v:ℝ)⁻¹ ≤ δ) (d1 : δ ≤ 1)
    (hi : E (E v) ≤ t) :
    0 < quadLevel v ∧ 0 < δ ∧ reps δ (quadLevel v) ≤ t ∧
    (t:ℝ)⁻¹ ≤ pairLoss δ (quadLevel v) ∧ (t:ℝ)⁻¹ ≤ rate δ (quadLevel v) ∧
    rate δ (quadLevel v) ≤ 1 := by
  have z := big.trans (E.grows v)
  have l := p100 z
  have d := Rate.small z ((WordEst.inv_mono (p100 big) (E.grows v)).trans dp)
  have a : Rate (E v) 1 (quadLevel v) :=
    (Rate.small z (le_refl _)).by_num 2 (by norm_num : (2:ℝ) = ((2:ℕ):ℝ)) (by decide) (by omega)
  have c := reps_cost z d a
  have pow := c.pow (Within.start c.base c.base)
  have q := (Within.start c.base (show 8 ≤ E v by omega)).mul pow
  have per := d.divide q (Nat.mul_pos (by decide) (pow_pos (reps_pos d.pos a.pos) _))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at per
  have ra := (d.multiply a).by_num 4 (by norm_num : (4:ℝ) = ((4:ℕ):ℝ)) (by decide) (by omega)
  have grow := WordEst.inv_mono (l.trans (E.grows _)) hi
  refine ⟨a.pos,d.pos,(c.pay (by omega)).trans hi,grow.trans (per.lower (by omega)),
    grow.trans (ra.lower (by omega)),?_⟩
  have cap : (E v:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ E v by omega))
  have l1 : quadLevel v ≤ 1 := by unfold quadLevel; linarith
  exact div_le_one_of_le₀ ((mul_le_one₀ d1 a.pos.le l1).trans (by norm_num)) (by norm_num)

theorem quad_start (big : primeP ≤ t) {d : ℕ} (price : jump 1 d ≤ jump 9 t) :
    E d+5 ≤ jump 12 t := by
  have lo := (E_le_jump 1 d).trans price
  have p := SecondChart.plus_nine ((p100 big).trans ((jump 9).grows t))
  exact (show E d+5 ≤ jump 9 t+9 by omega).trans (p.trans
    ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide))))

theorem quad_board (big : primeP ≤ k) : quadBoard k ≤ jump 4 k := by
  have eq : E (E (E k)) ≤ jump 2 k := Price.budget (Price.budget (E_le_jump 0 _))
  have p := SecondChart.plus_nine ((p100 big).trans ((jump 2).grows k))
  exact (show E (E (E k))+4 ≤ jump 2 k+9 by omega).trans (p.trans
    ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide))))

theorem quad_depth (big : primeP ≤ k) : quadDepth k ≤ jump 5 k := by
  have eq : E (E (E (E k))) ≤ jump 3 k :=
    Price.budget (Price.budget (Price.budget (E_le_jump 0 _)))
  have p := SecondChart.plus_nine ((p100 big).trans ((jump 3).grows k))
  exact (show E (E (E (E k)))+1 ≤ jump 3 k+9 by omega).trans (p.trans
    ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide))))

#print axioms quad_rates
#print axioms quad_start
end ConcreteF.Windows.Second
