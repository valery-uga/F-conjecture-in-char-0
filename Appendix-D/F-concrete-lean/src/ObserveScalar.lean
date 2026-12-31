import ObserveAction

/-! A word of motion along one direction is one scalar shift. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub)
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open Multiplicative
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 800000
variable {k I A : Type*} [Field k] [Fintype I] {n : ℕ}

def total (a : I → I → A → k) (u : Draw A I n) :=
  ∑ j : I × I × Fin n, (u j).elim 0 (a j.1 j.2.1)

def along (h : RatFunc k) (a : I → I → A → k) (i j : I) (s : A) :=
  ofAdd (C (a i j s)*h)

theorem word_total (h : RatFunc k) (a : I → I → A → k) (u : Draw A I n) :
    word (along h a) n u = ofAdd (C (total a u)*h) := by
  unfold word total
  generalize (Finset.univ : Finset (I × I × Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,ih,map_add,add_mul,ofAdd_add]
    cases e : u j <;> simp [along,step]

def bit (T : Table k) (x : RatFunc k) (c : Fin 4) (u : T.Point) :=
  Final.flag (T.read u x = c)

theorem bit_shift (T : Table k) (x : RatFunc k) (c : Fin 4) (g : Posn k) :
    shift T g (bit T x c) = bit T (g x) c := by
  funext u
  simp only [shift,bit,T.read_pull]

theorem bit_drift {T : Table k} {f : T.Point → ℝ} (hf : FiniteVec T f)
    {x : RatFunc k} (c : Fin 4) {g : Posn k} (eq : g x = x) :
    rootNorm T (shift T g (f * bit T x c) - f * bit T x c) ≤
      rootNorm T (shift T g f - f) := by
  rw [show shift T g (f*bit T x c) = shift T g f * shift T g (bit T x c) from rfl,
    bit_shift,eq,← sub_mul]
  refine rootNorm_mul_bound T ((hf.shift g).sub hf) fun u => ?_
  rw [bit,abs_of_nonneg (flag_nn _)]
  exact flag_le _

#print axioms bit_drift
#print axioms word_total
end ConcreteF.Windows.Observe
