import GroupExtract

/-! Recover the separate translation coefficients from a bound on the
entire rational function, using second finite differences. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions
open RationalSections.LabelHeight (sub sub_const sub_var)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

theorem unique_motion {r s : Groundˣ} {t b : Ground} {u v : (RatFunc Ground)ˣ}
    {h l : RatFunc Ground} (eq : motion r t u h = motion s b v l) :
    r = s ∧ t = b ∧ u = v ∧ h = l := by
  have ev (z) := Equiv.congr_fun eq z
  have e : h = l := by simpa using ev 0
  subst l
  have c : u = v := Units.ext (by simpa using ev 1)
  subst v
  have a := mul_left_cancel₀ u.ne_zero (add_left_cancel
    (show h+u.val*sub r t X = h+u.val*sub s b X from ev X))
  rw [sub_var,sub_var] at a
  have p : (r.val,t) = (s.val,b) := Two.sec_injective a
  exact ⟨Units.ext (Prod.mk.inj p).1,(Prod.mk.inj p).2,rfl,rfl⟩

theorem params {r : Groundˣ} {t : Ground} {u : (RatFunc Ground)ˣ} {h : RatFunc Ground}
    (sm : small omegaK d (motion r t u h)) :
    C r.val ∈ opSet omegaK d ∧ C t ∈ opSet omegaK d ∧ u.val ∈ opSet omegaK d ∧ h ∈ opSet omegaK d := by
  obtain ⟨s,b,v,l,a,c,k,m,eq⟩ := sm.represent
  obtain ⟨rfl,rfl,rfl,rfl⟩ := unique_motion eq
  exact ⟨a,c,k,m⟩

#print axioms params
end ConcreteF.Windows.Observe
