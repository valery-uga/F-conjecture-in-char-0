import ObserveNearLow

/-! Coefficient bounds for a motion fixing a quadratic anchor. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
variable {k : Type*} [Field k] {a b c r s t : k} {M ρ : ℝ} (v : AbsoluteValue k ℝ)
open ConcreteF.Final ConcreteF.Motions

structure ChartMotion (v : AbsoluteValue k ℝ) (ε : ℝ) (linear starred : Bool)
    (u : Posn k) : Prop where
  data : ∃ (s : kˣ) (t : k) (r : kˣ) (A B D : k),
    u = motion s t (Units.mk0 (C r.val) ((map_ne_zero _).mpr r.ne_zero)) (poly A B D) ∧
    (linear = true → A = 0) ∧ (starred = true → t = 0) ∧
    v (s.val-1) ≤ ε ∧ v t ≤ ε ∧ v (r.val-1) ≤ ε ∧
    v A ≤ ε ∧ v B ≤ ε ∧ v D ≤ ε

theorem in_window {ε : ℝ} {s r : kˣ} {linear starred : Bool}
    (hr : v (r.val-1) ≤ ρ) (hs : v (s.val-1) ≤ ρ) (ht : v t ≤ ρ)
    (h : ρ ≤ 1) (ha : v a ≤ M) (hb : v b ≤ M) (hc : v c ≤ M)
    (lin : linear = true → a = 0) (star : starred = true → t = 0)
    (le : ρ ≤ ε) (small : 11*ρ*M ≤ ε) :
    ChartMotion v ε linear starred (fixAt (poly a b c) s t r) := by
  have p := (v.nonneg _).trans ht
  have m := (v.nonneg _).trans ha
  refine ⟨s,t,r,(1-r.val*s.val^2)*a,(1-r.val*s.val)*b-2*r.val*s.val*t*a,
    (1-r.val)*c-r.val*t*(t*a+b),?_,fun l => by rw [lin l,mul_zero],star,
    hs.trans le,ht.trans le,hr.trans le,?_,(near_linear v hr hs ht h ha hb).trans small,?_⟩
  · rw [fixAt,fixed_offset]
  · refine (near_lead v hr hs h ha).trans ?_
    linarith only [small,mul_nonneg p m]
  refine (near_const v hr ht h ha hb hc).trans ?_
  linarith only [small,mul_nonneg p m]

#print axioms in_window
end ConcreteF.Windows.Observe
