import ConfineRates

/-!
# A joint witness along a confined line, including the depth bounds

The two points of each color and the point off the line are fixed.
The same function controls every short point dilation on the line
and every short translation parallel to it. The requested precision
does not enter the value of the coverage threshold.
-/
open scoped Classical
open ExplicitCurve
open ConcreteF.Final ConcreteF.CRT
open ConcreteF.TriEnergy (row)
open ConcreteF.Windows.Regular (p100)
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono width width_pos)
open ConcreteF.JointWindow (UnitVector Near Across)
noncomputable section
namespace ConcreteF.Confine
set_option maxHeartbeats 1250000
set_option maxRecDepth 4300
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {T : Table Ground} {W : T.Active → Prop} {o h : RatFunc Ground}
    {y z : Points} {u n d A : ℕ} {β η : ℝ}

theorem PairCoverage.lower {k : Edge} {c e : ℕ}
    (good : PairCoverage T W y z k c d β η) (ed : e ≤ d) : PairCoverage T W y z k c e β η := by
  obtain ⟨f,hit,spec⟩ := good
  exact ⟨f,hit,fun i => ⟨(spec i).1,(spec i).2.weaken (Finset.Subset.refl _)
    le_rfl ed le_rfl⟩⟩

theorem joint (K : Size) (a : Data T W u n o h y z)
    (big : primeP ≤ u) (low : u+5 ≤ A)
    (hb : (A:ℝ)⁻¹ ≤ β) (ht : β ≤ 1) (he : (A:ℝ)⁻¹ ≤ η) (he1 : η ≤ 1)
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 6 K (E A) ≤ n) (cap : n ≤ d) :
    ∃ r, A ≤ r ∧ K r ≤ H 6 K (E A) ∧ ∃ f : T.Point → ℝ,
      UnitVector T f ∧ Joint T f (sites r) (r:ℝ)⁻¹ u (K r) η o h ∧
      mass T.wt (fun i => W i ∧ f (row T T.core i) < finalLevel β) ≤ 6*β := by
  have up := (Nat.le_add_right _ 5).trans low
  have high := big.trans up
  have m := p100 high
  have q := WordEst.inv_pos_of m
  have bp := q.trans_le hb
  have ep := q.trans_le he
  have rule := valid bp ht ep he1
  have base : scalarBound primeP ≤ E A := (scalarWithin le_rfl high).pay (by omega)
  obtain ⟨length,tol,_⟩ := rates high hb ht he he1
  have cost := joint_cost K (high.trans (E.grows A))
  obtain ⟨c,ac,paid,ready⟩ := four a (H 4 K) (high.trans (E.grows _)) base
    (up.trans (E.grows _)) bp ht rule.prior tol test ex (cost.trans lim) cap
  have height := (E.grows _).trans ac
  have bigc := high.trans height
  have l := length.trans ac
  have budget := high_cost K bigc l
  have qk := (E.grows c).trans (K.grows (E c))
  have ck := low.trans (height.trans qk)
  obtain ⟨f,good,normal,cover⟩ := combine_four rule big ck bigc a.hy a.hz a.left a.right
    a.diffY a.diffZ (fun k => (ready k).lower budget)
  have width := width_paid big (low.trans height) l
  have kp : K (E c) ≤ H 6 K (E A) :=
    (show K (E c) ≤ depthIn β η (K (E c)) from
      (Nat.le_add_right _ 2).trans (Nat.le_add_right _ _)).trans
      (budget.trans (paid.trans ((Nat.le_add_right _ 4).trans cost)))
  refine ⟨E c,height.trans (E.grows _),kp,f,good,?_,cover⟩
  intro x mx lx
  have mono := sites_mono (E.grows c)
  exact ⟨(normal x mx lx).1.weaken mono width le_rfl le_rfl,fun y my ly =>
    ((normal x mx lx).2 y my ly).weaken mono width le_rfl le_rfl⟩

theorem at_level (k : ℕ) (a : Data T W u n o h y z)
    (big : primeP ≤ u) (low : u+5 ≤ A)
    (hb : (A:ℝ)⁻¹ ≤ β) (ht : β ≤ 1) (he : (A:ℝ)⁻¹ ≤ η) (he1 : η ≤ 1)
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : Windows.jump (k+8) A ≤ n) (cap : n ≤ d) :
    ∃ r, A ≤ r ∧ Windows.jump k r ≤ Windows.jump (k+8) A ∧ ∃ f : T.Point → ℝ,
      UnitVector T f ∧ Joint T f (sites r) (r:ℝ)⁻¹ u (Windows.jump k r) η o h ∧
      mass T.wt (fun i => W i ∧ f (row T T.core i) < finalLevel β) ≤ 6*β := by
  have upper : H 6 (Windows.jump k) (E A) ≤ Windows.jump (k+8) A :=
    (Windows.Regular.later k _).trans (((Windows.jump _).mono (Windows.E_le_jump 0 _)).trans
      (Windows.jump_comp (Nat.lt_succ_self _) (by omega)))
  obtain ⟨r,ar,kr,w⟩ := joint (Windows.jump k) a big low hb ht he he1 test ex (upper.trans lim) cap
  exact ⟨r,ar,kr.trans upper,w⟩

#print axioms joint
#print axioms at_level
end ConcreteF.Confine
