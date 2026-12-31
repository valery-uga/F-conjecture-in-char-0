import VecBasic
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Finite sums of shifts for a commutative action

Group algebra multiplication encodes composition of shifts. All products
appearing in the two energy experiments live in the same commutative
ring, even though the ambient group of positions need not commute.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {k G A S : Type*} [Field k] [CommGroup G]
    (T : Table k) (D : G →* Posn k)

abbrev Op (G : Type*) [CommGroup G] := MonoidAlgebra ℝ G

def atom (x : G) : Op G := MonoidAlgebra.of ℝ G x

theorem atom_one : atom (1 : G) = 1 := map_one _
theorem atom_mul (x y : G) : atom (x*y) = atom x * atom y := map_mul _ _ _

def shiftRep : G →* Module.End ℝ (T.Point → ℝ) where
  toFun x := { toFun := shift T (D x)
               map_add' := shift_add T _
               map_smul' := fun a f => shift_smul T _ a f }
  map_one' := LinearMap.ext (fun f => show shift T (D 1) f = f by rw [map_one,shift_one])
  map_mul' x y := LinearMap.ext (fun f => show shift T (D (x*y)) f =
    shift T (D x) (shift T (D y) f) by rw [map_mul,shift_mul])

def applyOp : Op G →ₐ[ℝ] Module.End ℝ (T.Point → ℝ) :=
  MonoidAlgebra.lift ℝ _ _ (shiftRep T D)

theorem apply_atom (x : G) (f : T.Point → ℝ) :
    applyOp T D (atom x) f = shift T (D x) f := by
  rw [applyOp,atom,MonoidAlgebra.lift_of]
  rfl

theorem apply_mul (x y : Op G) (f : T.Point → ℝ) :
    applyOp T D (x*y) f = applyOp T D x (applyOp T D y f) := by
  rw [map_mul,Module.End.mul_apply]

theorem apply_one (f : T.Point → ℝ) : applyOp T D 1 f = f := by rw [map_one]; rfl

theorem apply_comm (x y : Op G) (f : T.Point → ℝ) :
    applyOp T D x (applyOp T D y f) = applyOp T D y (applyOp T D x f) := by
  rw [← apply_mul,← apply_mul,mul_comm]

theorem apply_shift (x : Op G) (a : G) (f : T.Point → ℝ) :
    applyOp T D x (shift T (D a) f) = shift T (D a) (applyOp T D x f) := by
  rw [← apply_atom,← apply_atom,apply_comm]

theorem apply_finite (x : Op G) {f : T.Point → ℝ} (hf : FiniteVec T f) :
    FiniteVec T (applyOp T D x f) := by
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    rw [← show atom a = MonoidAlgebra.of ℝ G a from rfl,apply_atom]
    exact hf.shift _
  | add x y hx hy =>
    rw [map_add,LinearMap.add_apply]
    exact hx.add hy
  | smul a x hx =>
    rw [map_smul,LinearMap.smul_apply]
    exact hx.smul a

theorem apply_sum (L : Finset S) (x : S → Op G) (f : T.Point → ℝ) :
    applyOp T D (∑ v ∈ L, x v) f = ∑ v ∈ L, applyOp T D (x v) f := by
  rw [map_sum,LinearMap.sum_apply]

variable [Fintype A]

def P (q : A → ℝ) (x : A → G) : Op G := ∑ a, q a • atom (x a)
def R (q : A → ℝ) (x : A → G) : Op G := P q (fun a => (x a)⁻¹) * P q x

theorem apply_P (q : A → ℝ) (x : A → G) (f : T.Point → ℝ) :
    applyOp T D (P q x) f = mix T q (fun a => shift T (D (x a)) f) := by
  simp only [P,apply_sum,map_smul,LinearMap.smul_apply,apply_atom,mix_eq_sum]

variable [Fintype S]

def K (q : S → A → ℝ) (x : S → A → G) (L : Finset S) : Op G :=
  ∏ v ∈ (Finset.univ \ L), R (q v) (x v)

/-- A term after selecting the same size level at every place. -/
def Qsame (q : S → A → ℝ) (x : S → A → G) (f : T.Point → ℝ) :=
  (1/3:ℝ)*pair T f f + (2/3:ℝ)*pair T (applyOp T D (K q x ∅) f) f

/-- The corresponding finite sum when size levels are drawn independently. -/
def Qind (q : S → A → ℝ) (x : S → A → G) (f : T.Point → ℝ) :=
  ∑ L : Finset S, (1/3:ℝ)^L.card * (2/3:ℝ)^(Fintype.card S - L.card) *
    pair T (applyOp T D (K q x L) f) f

#print axioms apply_finite
#print axioms apply_comm
#print axioms apply_P
end ConcreteF.TriEnergy.Spectral
