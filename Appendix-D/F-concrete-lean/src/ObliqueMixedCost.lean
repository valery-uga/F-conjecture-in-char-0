import ObliqueMixedBase
import TransverseCost

/-! # Bounded depth and precision for the mixed base estimate -/
open scoped Classical
open ExplicitCurve (E P)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_fin sites_nonempty)
open ConcreteF.Motions ConcreteF.JointWindow ConcreteF.Windows
open ConcreteF.CRT (Within)
noncomputable section
namespace ConcreteF.ObliqueMixed
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {x y : ℕ} {β τ η : ℝ} {t c e : Ground} {r : Groundˣ}

def testDepth (y : ℕ) := E (E (E y))+1

theorem level_paid (big : primeP ≤ x) (hp : Valid β τ η)
    (bp : (x:ℝ)⁻¹ ≤ β) (tp : (x:ℝ)⁻¹ ≤ τ) :
    (E x:ℝ)⁻¹ ≤ JointWindow.level β τ :=
  (Regular.level_cost big (Regular.Rate.small big bp) (Regular.Rate.small big tp) hp).lower
    (by apply Nat.le_trans _ (Regular.p100 big); decide)

theorem rates (big : primeP ≤ x) (hp : Valid β τ η)
    (bp : (x:ℝ)⁻¹ ≤ β) (tp : (x:ℝ)⁻¹ ≤ τ) (ep : (x:ℝ)⁻¹ ≤ η) :
    (E x:ℝ)⁻¹ ≤ input β τ η ∧ steps β τ η ≤ E x := by
  have high := Regular.p100 big
  have q := Regular.rate_cost big (Regular.Rate.small big bp) (Regular.Rate.small big tp)
    (Regular.Rate.small big ep) hp
  have one := Within.start (by omega : 2 ≤ x) (by omega : 1 ≤ x)
  exact ⟨q.lower (by apply Nat.le_trans _ high; decide),
    (q.ceil.add one).pay (by apply Nat.le_trans _ high; decide)⟩

theorem depth_paid (big : primeP ≤ y) : testDepth y ≤ Windows.jump 8 y := by
  have hi := (Regular.p100 big).trans ((E.grows y).trans ((E.grows _).trans (E.grows _)))
  have m : E (E (E y)) ≤ Windows.jump 2 y := Price.budget (Price.budget (E_le_jump 0 y))
  exact (Nat.add_le_add (le_refl _) (by decide : 1 ≤ 9)).trans
    ((SecondChart.plus_nine hi).trans ((P.mono m).trans
      ((P_le_jump 2 _).trans (jump_comp (by decide) (by decide)))))

theorem budget_paid (big : primeP ≤ y) (le : steps β τ η ≤ y) :
    JointWindow.budget β τ η (testDepth y) ≤ Windows.jump 12 y := by
  have a := Transverse.budget_paid (big.trans (E.grows y)) (le.trans (E.grows _))
  have b : E (E (E (E y))) ≤ Windows.jump 3 y :=
    Price.budget (Price.budget (Price.budget (E_le_jump 0 y)))
  exact a.trans (b.trans (jump_order (by decide) _))

theorem contracting (big : primeP ≤ y) (le : steps β τ η ≤ y)
    (mt : RatFunc.C t ∈ opSet omegaK (E y)) :
    ∃ z : Groundˣ, RatFunc.C z.val ∈ opSet omegaK (testDepth y) ∧
      window (sites y) 2 z.val ∧
      z.val*t ∈ addWin (sites y) (shrink β τ η (y:ℝ)⁻¹) (testDepth y) := by
  let n := 4 * 2^steps β τ η * y
  have hi := Regular.p100 big
  have low := primeP_prime.two_le.trans big
  have a := Within.start low (le_refl y)
  have hn : 0 < n := by unfold n; positivity
  have nx : n ≤ E y := ((a.weaken (show 4 ≤ y by omega)).mul
    ((a.weaken low).pow (a.weaken le)) |>.mul a).pay (by omega)
  have pr : (n:ℝ)⁻¹ ≤ shrink β τ η (y:ℝ)⁻¹ := by
    rw [show n = 4 * 2^steps β τ η * y from rfl,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_ofNat,mul_inv,mul_comm,shrink,JointWindow.inner,div_eq_mul_inv]
  have hz : t ∈ addWin ∅ (shrink β τ η (y:ℝ)⁻¹/4) (E y) :=
    mem_addWin.mpr ⟨mt,fun a ha => (Finset.notMem_empty a ha).elim⟩
  obtain ⟨z,hm,hit⟩ := scalar_choice (big.trans (E.grows y)) le_rfl hn nx
    (Finset.empty_subset (sites y))
    (fun p h => ((sites_fin y p).mp h).trans ((E.grows _).trans (P.grows _))) pr pr hz
  obtain ⟨mz,_,wz⟩ := mem_mulWin.mp hm
  exact ⟨z,opSet_mono _ (Nat.le_succ _) mz,wz,hit⟩

theorem displacement (big : primeP ≤ y) (mc : RatFunc.C c ∈ opSet omegaK y)
    (me : RatFunc.C e ∈ opSet omegaK y) (mr : RatFunc.C r.val ∈ opSet omegaK y) :
    RatFunc.C (e*(r.val-1)/c) ∈ opSet omegaK (E y) := by
  have hi : y+3 ≤ E y := (Nat.add_le_add (le_refl _) (by decide : 3 ≤ 9)).trans
    ((SecondChart.plus_nine (Regular.p100 big)).trans (Budget.ground_le_E _))
  rw [map_div₀,map_mul,map_sub,map_one]
  exact opSet_mono _ hi (opSet_div (opSet_mul (opSet_mono _ (by omega) me)
    (opSet_sub mr (opSet_one _ _))) (opSet_mono _ (by omega) mc))

#print axioms level_paid
#print axioms rates
#print axioms depth_paid
#print axioms budget_paid
#print axioms contracting
#print axioms displacement
end ConcreteF.ObliqueMixed
