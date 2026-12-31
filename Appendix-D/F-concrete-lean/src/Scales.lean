import Fixed
import Depth
import FolnerTableRows
import CRTJoint
import LocalHesseCandidates
import LocalHesseCRT
import LocalHesseConcrete
import NetConclusion
import ChartJoint

/-!
# The bounded observation table and the actual finite quotients

The coefficient field, power basis and bound are fixed in advance, as in
Theorem 1.1. The finite observation table has a common group coordinate for
every elementary rational operation of the specified depth.
-/
open scoped NumberField Classical
open NumberField RationalSections RationalSections.Localization
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF

set_option exponentiation.threshold 8192

structure Core (T : Table Ground) : Prop where
  tests : T.tests omegaK actionDepth
  boundary : T.Boundary omegaK actionDepth
  expand : (T.expand omegaK actionDepth).card ≤ 2*T.core.card
  size : actionDepth*(T.expand omegaK actionDepth).card ≤ (actionDepth+1)*T.core.card

theorem depth_lower : 2^32 ≤ actionDepth :=
  (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by decide : 32 ≤ 4096)).trans action_large

theorem core_of_decomposition (de : decomposed fixedLabels) :
    ∃ T : Table Ground, Core T := by
  have m := (show 100 ≤ (2:ℕ)^32 by decide).trans depth_lower
  obtain ⟨T,a,b,c,d⟩ := folner_table m action_cost de
  exact ⟨T,a,b,c,d⟩

theorem core_of_zero (zero : minorTotal fixedLabels = 0) :
    ∃ T : Table Ground, Core T :=
  core_of_decomposition ((minor_zero_iff _).mp zero)

theorem Core.law {T : Table Ground} (h : Core T) :
    ArrayLaw (opSet omegaK actionDepth) T.wt T.colors := T.law h.tests

theorem order_pos : 0 < 3*primeP := Nat.mul_pos (by decide) primeP_prime.pos
local instance fixed_order : NeZero (3 * primeP) := ⟨order_pos.ne'⟩
local instance fixed_order_rat : NeZero ((3 * primeP : ℕ) : ℚ) :=
  ⟨Nat.cast_ne_zero.mpr order_pos.ne'⟩
local instance fixed_cyclo : IsCyclotomicExtension {3 * primeP} ℚ Ground :=
  CyclotomicField.isCyclotomicExtension _ _

def zetaO : 𝓞 Ground := ⟨Nine.zeta,Nine.zeta_primitive.isIntegral (by decide)⟩

private theorem power_small {k : Type} [Field k] (w : k) {p d : ℕ} (h : p ≤ d) :
    RatFunc.C (w^p) ∈ opSet w d := by
  rw [map_pow]
  exact opSet_mono _ h (CRT.pow_depth w p)

theorem zetaC_mem {d : ℕ} (hd : primeP ≤ d) :
    RatFunc.C (algebraMap (𝓞 Ground) Ground zetaO) ∈ opSet omegaK d := by
  change RatFunc.C (omegaK ^ primeP) ∈ _
  exact power_small omegaK hd

/-- One finite family of finite places. The two positive depths can
differ. No test on weights or signs is included here. -/
structure Scales where
  V : Type
  fin : Fintype V
  inhabited : Nonempty V
  place : V → PrimeOf Ground
  inj : Function.Injective place
  m : V → ℕ
  n : V → ℕ
  hm : ∀ v, NeZero (m v)
  hn : ∀ v, NeZero (n v)
  d : ℕ
  big : primeP ≤ d
  room : d+15 ≤ actionDepth
  first : letI := fin
          CRT.liftDepth (3*primeP) (CRT.modulus place m) ≤ d
  second : letI := fin
           CRT.liftDepth (3*primeP) (CRT.modulus place n) + 3 ≤ actionDepth

attribute [instance] Scales.fin Scales.inhabited Scales.hm Scales.hn

theorem enlargeLifts {A K R : Type} [CommRing A] [Field K] [CommRing R]
    {G : QuotientLift A K R} {w : K} {d e : ℕ} (de : e ≤ d)
    (h : G.SmallLifts w e) : G.SmallLifts w d :=
  fun x => opSet_mono _ de (h x)

private theorem genericGlobal {k V : Type} [Field k] [NumberField k] [Fintype V]
    {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ k] {w : k}
    (hw : IsPrimitiveRoot w n) (π : V → PrimeOf k) (m : V → ℕ)
    (inj : Function.Injective π) {d : ℕ} (hd : CRT.liftDepth n (CRT.modulus π m) ≤ d) :
    (CRT.jointLift hw π m inj).SmallLifts w d :=
  enlargeLifts hd (CRT.jointLift_small hw π m inj)

private theorem genericLocal {k V : Type} [Field k] [NumberField k] [Fintype V]
    {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ k] {w : k}
    (hw : IsPrimitiveRoot w n) (π : V → PrimeOf k) (m : V → ℕ)
    (v : V) {d : ℕ} (hd : CRT.liftDepth n (CRT.modulus π m) ≤ d) :
    (CRT.localLift hw π m v).SmallLifts w d :=
  enlargeLifts hd (CRT.localLift_small hw π m v)

namespace Scales
variable (Q : Scales)

abbrev O := 𝓞 Ground
abbrev R (v : Q.V) := CRT.R (Q.place v) (Q.m v)
abbrev R' (v : Q.V) := CRT.R (Q.place v) (Q.n v)
abbrev Z (v : Q.V) := CRT.res (Q.place v)

def π (v : Q.V) : Q.R v →+* Q.Z v := CRT.projection (Q.place v) (Q.m v)
def π' (v : Q.V) : Q.R' v →+* Q.Z v := CRT.projection (Q.place v) (Q.n v)

def L (v : Q.V) : QuotientLift O Ground (Q.R v) :=
  CRT.localLift omegaK_primitive Q.place Q.m v
def L' (v : Q.V) : QuotientLift O Ground (Q.R' v) :=
  CRT.localLift omegaK_primitive Q.place Q.n v
def G : QuotientLift O Ground (∀ v, Q.R v) :=
  CRT.jointLift omegaK_primitive Q.place Q.m Q.inj
def G' : QuotientLift O Ground (∀ v, Q.R' v) :=
  CRT.jointLift omegaK_primitive Q.place Q.n Q.inj

theorem link (v : Q.V) : (Q.L v).DepthLink (Q.L' v) (Q.π v) (Q.π' v) :=
  CRT.lift_depthLink omegaK_primitive Q.place Q.m Q.n v

theorem same (v : Q.V) : (Q.L v).emb = Q.G.emb := rfl
theorem red (v : Q.V) (x : O) : (Q.L v).red x = Q.G.red x v := rfl
theorem same' (v : Q.V) : (Q.L' v).emb = Q.G'.emb := rfl
theorem red' (v : Q.V) (x : O) : (Q.L' v).red x = Q.G'.red x v := rfl

theorem rate (v : Q.V) : nonunitRate (Q.R v) ≤ 1/2^816 :=
  CRT.rate_816 primeP_prime primeP_large (Q.place v) (Q.m v)

theorem rate' (v : Q.V) : nonunitRate (Q.R' v) ≤ 1/2 :=
  (CRT.rate_816 primeP_prime primeP_large (Q.place v) (Q.n v)).trans (by norm_num)

theorem root_cube : (Q.G.emb zetaO)^3 = 1 := Nine.zeta_primitive.pow_eq_one
theorem root_ne : Q.G.emb zetaO ≠ 1 := Nine.zeta_primitive.ne_one (by decide)
theorem root_mem : RatFunc.C (Q.G.emb zetaO) ∈ opSet omegaK Q.d :=
  zetaC_mem Q.big

def ζ (v : Q.V) := (Q.L v).red zetaO
theorem root_quad (v : Q.V) : (Q.ζ v)^2 + Q.ζ v + 1 = 0 :=
  quotient_root Q.root_cube Q.root_ne (Q.L v)

set_option maxRecDepth 2560
set_option maxHeartbeats 1000000
theorem global_small : Q.G.SmallLifts omegaK Q.d :=
  genericGlobal omegaK_primitive Q.place Q.m Q.inj Q.first

theorem local_small (v : Q.V) : (Q.L v).SmallLifts omegaK Q.d :=
  genericLocal omegaK_primitive Q.place Q.m v Q.first

theorem global_small' : Q.G'.SmallLifts omegaK (actionDepth - 3) :=
  genericGlobal omegaK_primitive Q.place Q.n Q.inj (Nat.le_sub_of_add_le Q.second)

abbrev Draw := JointDraw Q.ζ
theorem has_draw : Nonempty Q.Draw := joint_nonempty Q.root_quad Q.rate

theorem has_offsets : ∃ ξ, JointOffsets Q.G Q.L Q.G' Q.L' zetaO ξ :=
  joint_offsets_exist Q.same Q.red Q.link Q.same' Q.red' zetaO

theorem room7 : opSet omegaK (Q.d+7) ⊆ opSet omegaK actionDepth :=
  opSet_mono _ ((Nat.add_le_add_left (by decide : 7 ≤ 15) Q.d).trans Q.room)

end Scales

#print axioms core_of_decomposition
#print axioms core_of_zero
#print axioms Scales.root_mem
#print axioms Scales.rate
#print axioms Scales.has_draw
#print axioms Scales.has_offsets
end ConcreteF
