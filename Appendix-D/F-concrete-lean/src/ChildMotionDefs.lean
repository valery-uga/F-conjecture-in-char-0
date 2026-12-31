import ChildMotionChart
import PencilAlgebra
import VecTreeMatch

/-!
# The two displaced child dilations

The base center of a row dilation with slope m is −m. Conjugation
by the return q sends that center to c + q(−m−c). Its displacement
in the ratio of the two actions is therefore (q−1)(m+c).
-/
open scoped Classical
open ConcreteF.Motions ConcreteF.TriEnergy
open RationalSections.LabelHeight (sub sub_comp sub_const sub_var)
noncomputable section
namespace ConcreteF.Child
set_option maxHeartbeats 360000
set_option maxRecDepth 4000

variable {k : Type*} [Field k] {c w : k} {q : kˣ} {d : ℕ}

def coeff (c : k) (q : kˣ) (i : Fin 2) := (q.val-1)*(pairM k i+c)

def trans (c : k) (q : kˣ) (i : Fin 2) (s : k) := baseShift (coeff c q i * s)

def turn (c : k) (q : kˣ) (i : Fin 2) (r : kˣ) :=
  base c q * Tree.pairAction k i r * (base c q)⁻¹

theorem coeff_ne (hc : c ≠ 0) (ho : c ≠ 1) (hq : q ≠ 1) (i : Fin 2) :
    coeff c q i ≠ 0 := by
  have q1 : q.val ≠ 1 := fun e => hq (Units.ext e)
  refine mul_ne_zero (sub_ne_zero.mpr q1) ?_
  fin_cases i
  · change (0:k)+c ≠ 0
    rwa [zero_add]
  change (-1:k)+c ≠ 0
  rw [add_comm,← sub_eq_add_neg]
  exact sub_ne_zero.mpr ho

theorem coeff_mem (hc : RatFunc.C c ∈ opSet w d)
    (hq : RatFunc.C q.val ∈ opSet w d) (i : Fin 2) :
    RatFunc.C (coeff c q i) ∈ opSet w (d+3) := by
  have m : RatFunc.C (pairM k i) ∈ opSet w (d+1) := by
    fin_cases i
    · change RatFunc.C (0:k) ∈ _
      rw [map_zero]
      exact opSet_zero _ _
    change RatFunc.C (-1:k) ∈ _
    rw [map_neg,map_one]
    exact opSet_neg (opSet_one _ _)
  rw [coeff,map_mul,map_sub,map_one,map_add]
  exact opSet_mul (opSet_mono _ (Nat.le_succ _) (opSet_sub hq (opSet_one _ _)))
    (opSet_add m (opSet_mono _ (Nat.le_succ _) hc))


#print axioms coeff_ne
#print axioms coeff_mem
end ConcreteF.Child
