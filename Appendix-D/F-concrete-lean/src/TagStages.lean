import TagRead

/-! Order the two regular assignments. The first width sets the size of
the parent plane before the second width is requested. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.Windows.Regular (Tags)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1000000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x y : ℕ} {a : First T x}

def movePlane (m : ℕ) := jump 6 m

structure Mid (a : First T x) (y : ℕ) where
  tags : Tags T y 93000
  atTime : ℕ
  low : tags.r ≤ atTime
  high : atTime ≤ jump 90000 tags.r
  s : a.V → ℕ
  bound : ∀ v, 0 < s v ∧ s v ≤ atTime
  earlier : PlaneMovement T omegaK (jump 80000 atTime)
    (fun v => tags.part (a.p v)) a.p s (points y)

structure Finishing (m : Mid a y) where
  tags : Tags T (movePlane m.atTime) 76000
  atTime : ℕ
  low : tags.r ≤ atTime
  high : atTime ≤ jump 75000 tags.r
  d : a.V → ℕ
  bound : ∀ v, 0 < d v ∧ d v ≤ atTime
  error : a.V → ℝ
  sum : ∑ v, error v ≤ 1/2^900
  observe : ∀ v, CongruenceLaw (a.p v) (d v) omegaK (jump 20000 atTime)
    (Final.cut T.wt (tags.part (a.p v))) T.colors (error v)

namespace Mid
variable (m : Mid a y)

theorem enters : y ≤ m.atTime :=
  ((jump 1000).grows _).trans (m.tags.low.trans m.low)

theorem cap : m.atTime ≤ jump 95000 y :=
  m.high.trans ((jump_order (by decide : 90000 ≤ 93000+5) _).trans
    (m.tags.cap.trans (jump_order (by decide) _)))

theorem plane_cap : movePlane m.atTime ≤ jump 95001 y :=
  ((jump 6).mono m.cap).trans (jump_comp (by decide) (by decide))

theorem old (hy : Inner a.clock y) : first a.clock ≤ m.atTime := hy.early.trans m.enters

theorem big (hy : Inner a.clock y) : primeP ≤ m.atTime := a.enough.trans (m.old hy)
end Mid

namespace Finishing
variable {m : Mid a y} (z : Finishing m)

theorem enters : m.atTime ≤ z.atTime :=
  ((jump 6).grows _).trans (((jump 1000).grows _).trans (z.tags.low.trans z.low))

theorem after : z.atTime ≤ jump 78000 m.atTime :=
  z.high.trans ((jump_order (by decide : 75000 ≤ 76000+5) _).trans
    (z.tags.cap.trans (jump_comp (by decide) (by decide))))

theorem early : z.atTime ≤ jump 100000 y :=
  z.after.trans (((jump 78000).mono m.cap).trans (jump_comp (by decide) (by decide)))

theorem exits : E (late z.atTime) ≤ inside y :=
  (E.mono ((jump 70000).mono z.early)).trans
    ((E_le_jump 0 _).trans (((jump 0).mono
      (jump_comp (by decide : 70000 < 100001) (by decide : 100000 < 100001))).trans
        (jump_comp (by decide) (by decide))))

theorem mid_depth : late z.atTime ≤ jump 80000 m.atTime :=
  ((jump 70000).mono z.after).trans (jump_comp (by decide) (by decide))

theorem mid_limit : late z.atTime ≤ jump 93000 m.tags.r :=
  z.mid_depth.trans (((jump 80000).mono m.high).trans (jump_comp (by decide) (by decide)))

theorem parent_limit : late z.atTime ≤ jump 76000 z.tags.r :=
  ((jump 70000).mono z.high).trans (jump_comp (by decide) (by decide))

theorem parent_depth (hy : Inner a.clock y) : P (middle z.atTime)+5 ≤ jump 20000 z.atTime := by
  have h := (Regular.p100 (m.big hy)).trans (z.enters)
  have u := (P_le_jump 10000 _).trans (jump_twice 10000 z.atTime)
  exact (Nat.add_le_add u (by decide : 5 ≤ 9)).trans
    (RayStage.prep h (by decide : 10000+1 < 20000))

def toSecond (hy : Inner a.clock y) : Second a y where
  range := hy
  clock := z.atTime
  enters := m.enters.trans z.enters
  exits := z.exits
  s := m.s
  m := z.d
  mids v := ⟨(m.bound v).1,(m.bound v).2.trans (z.enters.trans (middle_ge _))⟩
  depths v := ⟨(z.bound v).1,(z.bound v).2.trans (middle_ge _)⟩
  M v := m.tags.part (a.p v)
  A v := z.tags.part (a.p v)
  disj _ _ _ h k := a.injective (z.tags.unique h k)
  error := z.error
  sum := z.sum
  earlier := by
    intro r short clos
    exact m.earlier r (fun v p hp => (short v p hp).mono z.mid_depth) clos
  observe := by
    intro v p q hp hq
    have cost := z.parent_depth hy
    exact z.observe v p q ⟨opSet_mono _ cost hp.1,opSet_mono _ cost hp.2⟩
      ⟨opSet_mono _ cost hq.1,opSet_mono _ cost hq.2⟩

#print axioms toSecond
end Finishing
end ConcreteF.Windows
