import ResidualBatch
import ResidualAllocate
import CRTLatticeCommon

/-!
# All rounds of an arithmetic experiment in the specified number field

A program contains the actual lists obtained in response to the
requests. It does not specify any multiplier grid, cell decomposition,
coupling, probability on scalars, or test of a vector. This file
constructs a single grid supporting every round, with a common explicit
operation depth.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve MeasureTheory
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.TriEnergy.Tree
open ConcreteF.TriEnergy.Residual.Cyclic
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4700
set_option maxHeartbeats 2100000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

def scaleSize (C : ℕ) := E (E (netDepth (E C)))
def supportDepth (C : ℕ) := E (E (E (E (scaleSize C))))

theorem scale_big (C : ℕ) : E (E C) ≤ scaleSize C := by
  apply E.mono
  apply E.mono
  exact (E.grows C).trans ((E.grows _).trans ((E.grows _).trans
    ((E.grows _).trans (Nat.le_succ _))))

theorem scale_grows (C : ℕ) : C ≤ scaleSize C :=
  (E.grows C).trans ((E.grows _).trans (scale_big C))

theorem support_grows (C : ℕ) : C ≤ supportDepth C :=
  (scale_grows C).trans ((E.grows _).trans ((E.grows _).trans
    ((E.grows _).trans (E.grows _))))

variable {P : Finset Place} {I J X : Type} [Fintype I] [Fintype X]
    {o : Offer Groundˣ J} {pairs : Finset (Ground × Ground)} {t : ℝ} {C e : ℕ}

structure Program (P : Finset Place) (I X : Type) [Fintype I] [Fintype X]
    (o : Offer Groundˣ J) (pairs : Finset (Ground × Ground)) (t : ℝ) (C : ℕ) where
  rounds : ℕ
  enough : 1 < (rounds:ℝ)*t
  count : 2 ≤ (Fintype.card I:ℝ)*t
  big : primeP ≤ C
  pos : 0 < t
  small : t ≤ 1
  tol : t⁻¹ ≤ C
  sat : Saturated P
  cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ C
  span : rounds ≤ C
  slots : Fintype.card I ≤ C
  call : Fin rounds → I → J
  before : Fin rounds → ℕ
  after : Fin rounds → ℕ
  pay : ∀ r, E (after r) ≤ C
  data : ∀ r, Batch P (fun i => o.lists (call r i)) pairs X t (before r) (after r)
  ref : ℕ → Arc P
  source : ∀ r, (data r).old = ref r.val
  target : ∀ r, (data r).next = ref (r.val+1)

namespace Program
variable (p : Program P I X o pairs t C)

def stages (r : Fin p.rounds) := (p.data r).design

def nets (r : Fin p.rounds) : (p.stages r).mesh.Net :=
  paddedNet (p.data r).meshBig (p.pay r) p.cap

theorem after_le (r : Fin p.rounds) : p.after r ≤ C := (E.grows _).trans (p.pay r)

theorem estimates : CommonBounds p.stages p.nets (scaleSize C) := by
  have le := scale_grows C
  have cast : (C:ℝ) ≤ scaleSize C := Nat.cast_le.mpr le
  refine ⟨p.big.trans le,p.sat,fun v hv => (p.cap v hv).trans le,
    ?_,p.slots.trans le,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_fin]
    exact p.span.trans le
  · exact fun r i => ((p.data r).count i).trans ((p.after_le r).trans le)
  · exact fun r => padded_card (p.data r).meshBig (p.pay r) p.cap
  · exact fun r => (p.data r).caps.mono ((p.pay r).trans le)
  · exact fun r i a => ((p.data r).scalar i a).mono
      ((Nat.cast_le.mpr (p.after_le r)).trans cast)
  intro r s
  have b := padded_multipliers (p.data r).meshBig (p.pay r) (p.nets r) (p.data r).active
    (fun v _ => p.cap v.val v.property) s
  exact ⟨b.1.mono (Nat.cast_le.mpr
    ((E.mono (E.mono (p.pay r))).trans (scale_big C))),
    b.2.mono (Nat.cast_le.mpr ((E.grows _).trans (scale_big C)))⟩

abbrev Index := GenIndex p.stages p.nets
abbrev Exps := Grid p.Index C
def G := generators p.stages p.nets
def ctl := commonGrid p.stages p.nets p.estimates (scale_grows C)
def scale := commonScale p.stages p.nets p.estimates (scale_grows C)
def draw (g : p.Exps) := p.scale.round (point p.G g)

def checks (depth : supportDepth C ≤ e) (r : Fin p.rounds) :
    Reservation.GridChecks (p.stages r) omegaK e p.scale p.G C :=
  commonChecks p.stages p.nets p.estimates (scale_grows C) depth r

theorem arch (g : p.Exps) (x : Lattice.Space P) (v : InfinitePlace Ground) :
    ‖x.1 v - (Lattice.j p.ctl.n (point p.G g) (p.draw g x)).1 v‖ ≤
      ((E (scaleSize C):ℝ)^5)⁻¹ :=
  (r_arch p.ctl.hm p.ctl.hn (point p.G g) x v).trans (p.ctl.errArch g v)

theorem fin (g : p.Exps) (x : Lattice.Space P) (v : ↥P) :
    ‖x.2 v - (Lattice.j p.ctl.n (point p.G g) (p.draw g x)).2 v‖ ≤
      ((E (scaleSize C):ℝ)^5)⁻¹ :=
  (r_fin p.ctl.hm p.ctl.hn (point p.G g) x v).trans (p.ctl.errFin g v)

theorem samples (i : ℕ) (h : Idele P) : FiniteSamples (p.ref i).law (p.scale.round h) :=
  (p.ref i).finite (r_compact p.ctl.hm p.ctl.hn h)

#print axioms estimates
#print axioms checks
#print axioms arch
#print axioms fin
end Program
end ConcreteF.TriEnergy.Residual.FixedField
