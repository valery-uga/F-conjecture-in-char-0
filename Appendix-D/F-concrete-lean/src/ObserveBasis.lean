import ObserveFix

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
def splitScalar (s : I → k) (x y z : A → k) (i j l : I) (a : A) :=
  coeff (x a) (y a) (z a) (s i) (s j) (s l)

omit [Fintype I] in
theorem decompose (s : I → k) (inj : Function.Injective s) (x y z : A → k)
    (U V W : RatFunc k) (d : I → RatFunc k) (w : A → RatFunc k)
    (hd : ∀ i, d i = orbit U V W (s i))
    (hw : ∀ a, w a = C (x a)*U + C (y a)*V + C (z a)*W)
    (i j l : I) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (a : A) :
    ofAdd (w a) = along (d i) (splitScalar s x y z i) j l a *
      along (d j) (splitScalar s x y z j) i l a *
      along (d l) (splitScalar s x y z l) i j a := by
  unfold along splitScalar
  rw [←ofAdd_add,←ofAdd_add,hd,hd,hd,hw]
  exact congrArg ofAdd (interpolate (inj.ne ij) (inj.ne il) (inj.ne jl)
    (x a) (y a) (z a) U V W).symm

structure BasisData (h : RatFunc k) (w : A → RatFunc k) (I : Type*) where
  p : I → k
  inj : Function.Injective p
  s : I → kˣ
  t : I → k
  U : RatFunc k
  V : RatFunc k
  W : RatFunc k
  x : A → k
  y : A → k
  z : A → k
  dir : ∀ i, sub (s i) (t i) h = orbit U V W (p i)
  express : ∀ a, w a = C (x a)*U + C (y a)*V + C (z a)*W

namespace BasisData
variable {h : RatFunc k} {w : A → RatFunc k}
def parts (b : BasisData h w I) := splitScalar b.p b.x b.y b.z

def line (b : BasisData h w I) (i : I) := sub (b.s i) (b.t i) h

omit [Fintype I] in
theorem split (b : BasisData h w I) (i j l : I) (ij : i ≠ j) (il : i ≠ l)
    (jl : j ≠ l) (a : A) :
    ofAdd (w a) = along (b.line i) (b.parts i) j l a *
      along (b.line j) (b.parts j) i l a * along (b.line l) (b.parts l) i j a :=
  decompose b.p b.inj b.x b.y b.z b.U b.V b.W b.line w b.dir b.express i j l ij il jl a

#print axioms split
end BasisData
end ConcreteF.Windows.Observe
