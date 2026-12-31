import PoleChild

/-!
# Paying for the paths and all the choices on the retained draw

One union over the 81 ordered pairs of Hesse slots and the choices of
the two extra constants, the extra off-line point and the naming.
-/
open scoped Classical
open RationalSections.Rooted
open ConcreteF.Final ConcreteF.Windows
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.ManyPole.Ray
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def samples (c : ℕ) := jump 10007 c
def input (c : ℕ) := jump 10010 c

variable {c n : ℕ}

theorem bigger (big : primeP ≤ n) (cap : n ≤ jump 10003 c) :
    primeP ≤ samples c := big.trans (cap.trans (jump_order (by decide) _))

theorem charge (big : primeP ≤ n) (cap : n ≤ jump 10003 c) :
    (Fintype.card (Two.Index n × Hesse × Hesse):ℝ)*(2*(samples c:ℝ)⁻¹) ≤ localLoss/8 := by
  let v := jump 10006 c
  have pv : primeP ≤ v := big.trans (cap.trans (jump_order (by decide) _))
  have vl : 100 ≤ v := Regular.p100 pv
  have vp : (0:ℝ) < v := Nat.cast_pos.mpr (by omega)
  have sp : (0:ℝ) < samples c := Nat.cast_pos.mpr (primeP_prime.pos.trans_le (bigger big cap))
  have size : 54*v ≤ samples c := by
    refine le_trans ?_ ((WordEst.extra vl).trans
      ((P_le_jump 10006 _).trans (jump_twice 10006 c)))
    exact Nat.mul_le_mul_right _ (by omega)
  have e : 54*(samples c:ℝ)⁻¹ ≤ (v:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ sp vp,one_mul]
    exact_mod_cast size
  have q := mul_le_mul_of_nonneg_left e (show 0 ≤ (Fintype.card (Two.Index n):ℝ)*6 by positivity)
  have old := Support.total_loss big cap
  change (Fintype.card (Two.Index n):ℝ)*(6*(v:ℝ)⁻¹) ≤ localLoss/4 at old
  rw [Fintype.card_prod,show Fintype.card (Hesse × Hesse) = 81 by
    simp [Hesse],Nat.cast_mul,Nat.cast_ofNat]
  linarith only [q,old]

theorem sizes (big : primeP ≤ n) (cap : n ≤ jump 10003 c) :
    2048 ≤ samples c ∧ n+7 ≤ input c ∧ samples c ≤ input c ∧
    count (samples c) ≤ input c ∧ radius (count (samples c)) ≤ input c := by
  have pu := bigger big cap
  have hu : 2048 ≤ samples c :=
    (by decide +kernel : 2048 ≤ 2^816).trans (primeP_large.le.trans pu)
  have a := Regular.p100 pu
  have z : n+7 ≤ input c := by
    have q := cap.trans (jump_order (by decide : 10003 ≤ 10007) c)
    have m := (WordEst.extra a).trans ((P_le_jump 10007 _).trans (jump_twice 10007 c))
    have o : 2*samples c ≤ jump 10008 c :=
      (Nat.mul_le_mul_right (samples c) (by omega : 2 ≤ 10*samples c)).trans m
    refine le_trans ?_ (jump_order (by decide : 10008 ≤ 10010) c)
    change n ≤ samples c at q
    omega
  have len : count (samples c) ≤ jump 10008 c := (Row.Sc.pow_le_P a (by decide : 36 ≤ 125)).trans
    ((P_le_jump 10007 _).trans (jump_twice 10007 c))
  have cl : 100 ≤ count (samples c) := a.trans (Nat.le_self_pow (by decide : 36 ≠ 0) _)
  have r : radius (count (samples c)) ≤ P (count (samples c)) := by
    refine le_trans ?_ (WordEst.extra cl)
    have z := Nat.mul_le_mul_left (count (samples c)) cl
    unfold radius
    nlinarith only [z]
  exact ⟨hu,z,jump_order (by decide) _,len.trans (jump_order (by decide) _),
    r.trans (((P.mono len).trans ((P_le_jump 10008 _).trans (jump_twice _ _))).trans
      (jump_order (by decide) _))⟩

theorem payable (c : ℕ) :
    E (P (P (input c))) ≤ late c := by
  have a : P (input c) ≤ jump 10011 c :=
    (P_le_jump 10010 _).trans (jump_twice _ _)
  have b := (P.mono a).trans ((P_le_jump 10011 _).trans (jump_twice _ _))
  exact ((E.mono b).trans ((E_le_jump 10012 _).trans (jump_twice _ _))).trans
    (jump_order (by decide) _)

#print axioms charge
#print axioms sizes
end ConcreteF.ManyPole.Ray
