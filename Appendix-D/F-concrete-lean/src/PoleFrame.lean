import PoleEither

/-! A simple pole frame with a (possibly horizontal) linear tangent. -/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.Physical
open ConcreteF.LinearChild (loss pos top)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.PoleWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

structure Plane where
  p : Ground
  a : Ground
  b : Ground
  k : Groundˣ
  nz : b ≠ 0

namespace Plane
variable (d : Plane) {x p : ℕ} {T : Table Ground}

def dir := C d.a + C d.b/X

theorem nz_dir : d.dir ≠ 0 := by
  intro eq
  have e : d.dir * X = lin d.a d.b := by
    rw [dir,add_mul,div_mul_cancel₀ _ RatFunc.X_ne_zero,lin]
  rw [eq,zero_mul] at e
  have h : (d.a,d.b) = ((0,0) : Ground × Ground) :=
    Two.sec_injective (by change lin d.a d.b = lin 0 0; rw [←e]; simp [lin])
  exact d.nz (Prod.mk.inj h).2

def unit := Units.mk0 d.dir d.nz_dir
def chart := motion d.k 0 d.unit (C d.p)

theorem tangent : d.unit.val * sub d.k 0 X = lin (d.k.val*d.a) (d.k.val*d.b) := by
  rw [unit,Units.val_mk0,dir,sub_var,map_zero,add_zero,lin,map_mul,map_mul]
  have h := RatFunc.X_ne_zero (K:=Ground)
  field_simp

@[simp] theorem zero : d.chart 0 = C d.p := by simp [chart]
@[simp] theorem one : d.chart 1 = C d.p+d.dir := by simp [chart,unit]
theorem var : d.chart X = C d.p + lin (d.k.val*d.a) (d.k.val*d.b) := by
  rw [chart,motion_apply,tangent]

structure Short (x : ℕ) : Prop where
  p : C d.p ∈ opSet omegaK x
  k : C d.k.val ∈ opSet omegaK x
  a : C d.a ∈ opSet omegaK x
  b : C d.b ∈ opSet omegaK x

theorem short (s : d.Short x) : small omegaK (x+2) d.chart :=
  small_motion (opSet_mono _ (Nat.le_add_right _ 2) s.k)
    (by rw [map_zero]; exact opSet_zero _ _)
    (opSet_add (opSet_mono _ (Nat.le_succ _) s.a) (opSet_div s.b (opSet_X _ _)))
    (opSet_mono _ (Nat.le_add_right _ 2) s.p)

theorem certificate (core : Core T) (big : primeP ≤ p) (px : p ≤ x) (s : d.Short x)
    (room : jump 560 x ≤ actionDepth) :
    mass T.wt (fun i => LinearChild.triangle T d.chart p i ∧
      ¬ Cert (plane (jump 7 (jump 550 (x+2)))) (T.colors i ∘ d.chart)) ≤
        8*loss (jump 301 (x+2)) := by
  have high := big.trans px
  have low : x+2 ≤ jump 1 x := (Nat.add_le_add le_rfl (by decide : 2 ≤ 9)).trans
    ((SecondChart.plus_nine (Regular.p100 high)).trans (P_le_jump 1 _))
  have cap : jump 550 (x+2) ≤ jump 551 x :=
    ((jump 550).mono low).trans (jump_comp (by decide) (by decide))
  have lim := cap.trans ((jump_order (by decide : 551 ≤ 560) _).trans room)
  have small (a : Ground) (h : C a ∈ opSet omegaK x) :
      C (d.k.val*a) ∈ opSet omegaK (x+2) := by
    rw [map_mul]; exact opSet_mono _ (Nat.le_succ _) (opSet_mul s.k h)
  have bad := either core big (px.trans (Nat.le_add_right _ 2)) lim (d.short s)
    (opSet_mono _ (Nat.le_add_right _ 2) s.k) (small _ s.a) (small _ s.b) d.tangent
  have dep := (jump 301).grows (x+2)
  have t : d.chart X - d.chart 0 = lin (d.k.val*d.a) (d.k.val*d.b) := by
    rw [var,zero,add_sub_cancel_left]
  refine LinearChild.from_last core big ((px.trans (Nat.le_add_right _ 2)).trans dep)
    ((d.short s).mono dep) ⟨_,_,t⟩ ?_ (jump_comp (by decide) (by decide))
    (((jump 7).mono cap).trans ((jump_comp (by decide : 7 < 560) (by decide)).trans room)) bad
  rw [t]
  have up := (SecondChart.plus_nine (Regular.p100 (high.trans (Nat.le_add_right _ 2)))).trans
    (P_le_jump 301 _)
  exact opSet_mono _ ((Nat.add_le_add le_rfl (by decide : 2 ≤ 9)).trans up)
    (SecondChart.lin_mem (small _ s.a) (small _ s.b))

#print axioms certificate
end Plane
end ConcreteF.Windows.PoleWork
