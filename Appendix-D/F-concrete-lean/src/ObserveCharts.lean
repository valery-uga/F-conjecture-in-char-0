import ObserveBasis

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
namespace BasisData
variable {a b c : k}

def plainOne (hb : b ≠ 0) (c : k) (v w : A → k) (s : I → k) (hs : Function.Injective s) :
    BasisData (poly 0 b c) (fun i => poly 0 (v i) (w i)) I :=
  ⟨s,hs,fun _ => 1,s,poly 0 b c,derivative 0 b,C 0,
    fun i => v i / b,fun i => (w i - v i/b*c)/b,fun _ => 0,
    fun _ => translate _ _ _ _,fun _ => (expand_line hb _ _ _).symm⟩

def plainTwo [CharZero k] (ha : a ≠ 0) (b c : k) (u v w : A → k)
    (s : I → k) (hs : Function.Injective s) :
    BasisData (poly a b c) (fun i => poly (u i) (v i) (w i)) I :=
  let x := fun i => u i/a
  let y := fun i => (v i - x i*b)/(2*a)
  ⟨s,hs,fun _ => 1,s,poly a b c,derivative a b,C a,x,y,
    fun i => (w i - x i*c - y i*b)/a,fun _ => translate _ _ _ _,
    fun _ => (expand_quad ha _ _ _ _ _).symm⟩

def starOne (hb : b ≠ 0) (hc : c ≠ 0) (v w : A → k)
    (s : I → kˣ) (hs : Function.Injective s) :
    BasisData (poly 0 b c) (fun i => poly 0 (v i) (w i)) I :=
  ⟨fun i => (s i).val,fun _ _ e => hs (Units.ext e),s,fun _ => 0,
    C c,C b*X,C 0*X^2,fun i => w i/c,fun i => v i/b,fun _ => 0,
    fun _ => dilate _ _ _ _,fun _ => (expand_star_line hb hc _ _).symm⟩

def starTwo (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (u v w : A → k)
    (s : I → kˣ) (hs : Function.Injective s) :
    BasisData (poly a b c) (fun i => poly (u i) (v i) (w i)) I :=
  ⟨fun i => (s i).val,fun _ _ e => hs (Units.ext e),s,fun _ => 0,
    C c,C b*X,C a*X^2,fun i => w i/c,fun i => v i/b,fun i => u i/a,
    fun _ => dilate _ _ _ _,fun _ => (expand_star ha hb hc _ _ _).symm⟩

end BasisData
end ConcreteF.Windows.Observe
