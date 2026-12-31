import ReturnNested

/-! Near-identity dilations at the pole in normalized coordinates. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.CRT
open ConcreteF.TwoCenter (dilation dilation_apply)
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C X)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular (p100)
variable {v : AllPlaces Ground} {w n d : ℕ} {a : Groundˣ} {c : Ground}

theorem back_price (big : primeP ≤ w) :
    2*loss (E w) ≤ loss w ∧ 2*loss (E w)*scalarBound w ≤ loss w := by
  have tw := primeP_prime.two_le.trans big
  have pr := primeP_prime.pos.trans_le big
  have ep := pr.trans_le (E.grows _)
  have u := Within.start tw (le_refl _)
  have b := (u.weaken tw).mul (scalarWithin big le_rfl)
  have cost : 2*scalarBound w*w ≤ E w := (b.mul u).pay (by have := p100 big; omega)
  refine ⟨by simpa using Regular.multiplied_inv big tw (Budget.ground_le_E _),?_⟩
  rw [loss,loss,mul_right_comm,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast cost

theorem back_test (big : primeP ≤ w) (wd : w ≤ d) (dep : d+3 ≤ n)
    (hc : C c ∈ opSet omegaK w) (ma : C a.val ∈ opSet omegaK d)
    (near : placeNorm v (a.val-1) ≤ loss (E w)) :
    Child.base c a ∈ tests false false v n (loss w) := by
  have low := primeP_prime.two_le.trans (big.trans (E.grows _))
  have hi : loss (E w) ≤ 1/2 := by
    rw [loss,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast low)
  have inv : placeNorm v ((a⁻¹).val-1) ≤ 2*loss (E w) := by
    rw [Units.val_inv_eq_inv_val]; exact near_inv _ near hi
  have z : placeNorm v 0 ≤ loss w := by rw [map_zero]; exact (pos big).le
  have e : placeNorm v ((1-(a⁻¹).val)*c) ≤ loss w := by
    rw [map_mul]
    exact (mul_le_mul (near_flip _ inv) (Signed.ground_at big hc v)
      ((placeNorm v).nonneg _) (by have := pos (big.trans (E.grows _)); positivity)).trans (back_price big).2
  refine test_mem.mpr ⟨(Child.base_small (opSet_mono _ wd hc) ma).mono dep,
    a⁻¹,(1-(a⁻¹).val)*c,1,0,0,0,?_,by simp,by simp,
    inv.trans (back_price big).1,e,?_,z,z,z⟩
  · ext1 R
    simp [Child.base_apply,motion_apply,poly]
  simpa only [Units.val_one,sub_self] using z

theorem through_scale {x y z : Pt Ground} (h : Good x y z) (a : Groundˣ) :
    gT h * dilation 0 a = dilation (sec y) a * gT h := by
  ext1 R
  simp only [Equiv.Perm.mul_apply,gT_apply,dilation_apply,map_add,map_mul,map_sub,map_zero,
    C_fixed]
  ring

#print axioms back_test
end ConcreteF.Windows.Observe
