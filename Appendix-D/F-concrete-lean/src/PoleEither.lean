import PoleAxisFinish
import PoleConstant

/-! A horizontal test with the scale centered at zero on the source
variable. Constant and nonconstant tangent directions both qualify. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.Oblique (act)
open ConcreteF.LinearChild (loss)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.PoleWork
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x : ℕ} {s : Groundˣ} {u : (RatFunc Ground)ˣ}
    {y : RatFunc Ground} {a c : Ground}

theorem either (core : Core T) (big : primeP ≤ p) (le : p ≤ x)
    (room : jump 550 x ≤ actionDepth)
    (sm : small omegaK x (motion s 0 u y))
    (ms : C s.val ∈ opSet omegaK x) (ma : C a ∈ opSet omegaK x) (mc : C c ∈ opSet omegaK x)
    (eq : u.val * sub s 0 X = lin a c) :
    mass T.wt (LinearChild.last T (motion s 0 u y) p (jump 301 x) (jump 550 x)) ≤
      loss (jump 301 x) := by
  have hi := Regular.p100 (big.trans le)
  have grow : x+9 ≤ jump 301 x := (SecondChart.plus_nine hi).trans (P_le_jump _ _)
  have tang : motion s 0 u y X - motion s 0 u y 0 = lin a c := by
    rw [motion_apply,motion_apply,map_zero,mul_zero,add_zero,eq,add_sub_cancel_left]
  have dep : motion s 0 u y X - motion s 0 u y 0 ∈ opSet omegaK (jump 301 x) := by
    rw [tang]
    exact opSet_mono _ (by omega : x+2 ≤ jump 301 x) (SecondChart.lin_mem ma mc)
  have lin : isSection (motion s 0 u y X - motion s 0 u y 0) := ⟨a,c,tang⟩
  by_cases zero : a = 0
  · subst a
    have w : u.val * sub s 0 X = C c := by simpa [RationalSections.LabelHeight.lin] using eq
    have nc : c ≠ 0 := by
      intro h
      exact (mul_ne_zero u.ne_zero ((map_ne_zero _).mpr RatFunc.X_ne_zero)) (w.trans (by rw [h,map_zero]))
    let b : Context T p := ⟨x,hi,big,le,room,X,RatFunc.X_ne_zero,
      ⟨1,0,by simp [RationalSections.LabelHeight.lin]⟩,opSet_X _ _⟩
    exact b.axis_estimate core _ ⟨sm.mono ((jump 301).grows _),dep,lin,
      0,by rw [map_zero]; exact opSet_zero _ _,_,scale_const y nc w,fun _ => Or.inr rfl⟩
  let b : Context T p := ⟨x,hi,big,le,room,1,one_ne_zero,
    ⟨0,1,by simp [RationalSections.LabelHeight.lin]⟩,opSet_one _ _⟩
  have z : C (LinearChild.root s 0 a c) ∈ opSet omegaK (jump 301 x) := by
    rw [LinearChild.root,map_sub,map_zero,map_div₀,map_mul]
    exact opSet_mono _ (by omega : x+3 ≤ jump 301 x)
      (opSet_sub (opSet_zero _ _) (opSet_div (opSet_mul ms mc) (opSet_mono _ (Nat.le_succ _) ma)))
  refine b.axis_estimate core _ ⟨sm.mono ((jump 301).grows _),dep,lin,
    _,z,act _ (LinearChild.root s 0 a c),?_,fun _ => Or.inl rfl⟩
  change Signed.Scales (Row.motion (1:RatFunc Ground)) _
  rw [show Row.motion (1:RatFunc Ground) = Signed.moveConst by funext t; simp [Row.motion,Signed.moveConst]]
  exact LinearChild.contract zero eq

#print axioms either
end ConcreteF.Windows.PoleWork
