import ConfineFour

/-!
# Arithmetic price of joint confinement at two named pairs
-/
open scoped Classical
open ExplicitCurve
open ConcreteF.CRT ConcreteF.Windows.Regular
open ConcreteF.TriEnergy.Residual.FixedField (driftRate width)
open ConcreteF.JointWindow (steps)
noncomputable section
namespace ConcreteF.Confine
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {x u d : ℕ} {β η : ℝ}

def rounds (β η : ℝ) := steps β (mid β) (η/2)

theorem rates (big : primeP ≤ x) (hb : (x:ℝ)⁻¹ ≤ β) (ht : β ≤ 1)
    (he : (x:ℝ)⁻¹ ≤ η) (he1 : η ≤ 1) :
    rounds β η ≤ E x ∧ (driftRate β (driftIn β η))⁻¹ ≤ (E x:ℝ) ∧
    (E x:ℝ)⁻¹ ≤ finalLevel β := by
  have lo := huge big
  have a := Rate.small big hb
  have b := Rate.small big he
  have v := valid a.pos ht b.pos he1
  have c := a.pow (by omega : 3 ≤ x)
  have midRate : Rate x 4 (mid β) :=
    ((c.by_num (n:=2^15) _ (by norm_num) (by decide) (by omega)).by_num
      (n:=4) _ (by norm_num) (by decide) (by omega)).by_num
        (n:=2) _ (by norm_num) (by decide) (by omega)
  have out := (level_cost big a midRate v).by_num (n:=2) 2 (by norm_num) (by decide) (by omega)
  have j := b.by_num (n:=2) 2 (by norm_num) (by decide) (by omega)
  have k := rate_cost big a midRate j v
  have g := k.by_num (n:=4) 4 (by norm_num) (by decide) (by omega)
  have f := (c.by_num (n:=2^16) (2^16) (by norm_num) (by decide) (by omega)).by_num
    (n:=1024) 1024 (by norm_num) (by decide) (by omega)
  have one := Within.start (by omega : 2 ≤ x) (by omega : 1 ≤ x)
  exact ⟨(k.ceil.add one).pay (by apply Nat.le_trans _ lo; decide),
    (f.minimum g).pay (by apply Nat.le_trans _ lo; decide),out.lower (by omega)⟩

def denom (u c : ℕ) (β η : ℝ) :=
  (scalarBound (u+5)+1)*(4*2^rounds β η*(10*c^6))

theorem width_paid (big : primeP ≤ u) (lo : u+5 ≤ x) (hr : rounds β η ≤ x) :
    (E x:ℝ)⁻¹ ≤ widthOut u β η (width x) := by
  have high := huge big
  have ct := Within.start (show 2 ≤ x by omega) (le_refl x)
  have num := (scalarWithin (big.trans (Nat.le_add_right u 5)) lo).add
    (ct.weaken (by omega : 1 ≤ x))
  have s := (ct.weaken (by omega : 4 ≤ x)).mul
    ((ct.weaken (by omega : 2 ≤ x)).pow (ct.weaken hr))
  have t := (ct.weaken (by omega : 10 ≤ x)).mul (ct.pow (ct.weaken (by omega : 6 ≤ x)))
  have le : denom u x β η ≤ E x := (num.mul (s.mul t)).pay (by omega)
  have xp : 0 < x := by omega
  have pos : 0 < denom u x β η := by unfold denom; positivity
  refine (inv_anti₀ (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr le)).trans_eq ?_
  unfold denom rounds widthOut TriEnergy.Pencil.shrink JointWindow.shrink JointWindow.inner
    TriEnergy.Residual.FixedField.width
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_inv,
    div_eq_mul_inv]
  ring

theorem high_cost (K : Size) (big : primeP ≤ x) (h : rounds β η ≤ x) :
    depthIn β η (K (E x)) ≤ H 4 K x := by
  have high := huge big
  have xs := (H 3 K).grows x
  have le := (pays_call (H 2) K _).trans (Pencil.late_price K x)
  have l : 4*H 3 K x+40 ≤ P (H 3 K x) := RayStage.fit (by omega)
  change K (E x)+2+3*rounds β η ≤ _
  exact (show _ ≤ P (H 3 K x) by omega).trans
    ((Budget.ground_le_E _).trans ((Pencil.E_size K 3 _).trans (Pencil.twice_size K 3 _)))

theorem joint_cost (K : Size) (big : primeP ≤ x) :
    H 3 (H 4 K) x+4 ≤ H 6 K x := by
  have other := levels_mono (by decide : 3 ≤ 4) (H 4 K) x
  have m := p100 big
  have z := Pencil.priced (u:=0) K big (by omega)
  omega

#print axioms rates
#print axioms width_paid
#print axioms high_cost
#print axioms joint_cost
end ConcreteF.Confine
