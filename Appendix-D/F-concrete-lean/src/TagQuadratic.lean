import TagFrameLinear

/-! A quadratic is a constant plus a linear direction in any good child chart. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
open RatFunc (C X)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x y z : Pt Ground} {n : ℕ} {a b c : Ground}

def quad (a b c : Ground) := C a * X^2 + C b * X + C c

theorem quadratic_chart (h : Good x y z) (hx : Bdd omegaK n x) (hy : Bdd omegaK n y)
    (hz : Bdd omegaK n z) (ha : C a ∈ opSet omegaK n)
    (hb : C b ∈ opSet omegaK n) (hc : C c ∈ opSet omegaK n) :
    ∃ v : Ground, ∃ l : RatFunc Ground, C v ∈ opSet omegaK (n+12) ∧
      isSection l ∧ l ∈ opSet omegaK (n+12) ∧
      C v + (gT h l-gT h 0) = quad a b c := by
  let r := shift y z
  let e := ell y z
  let l := (C a * (U h).symm X + (C b+C a*C r)) / C e
  have cr := shift_mem hy hz
  have ce := ell_mem hy hz
  refine ⟨c + (b+a*r)*r,l,?_,?_,?_,?_⟩
  · simp only [map_add,map_mul]
    refine opSet_mono _ (by omega : n+6 ≤ n+12) ?_
    exact opSet_add (opSet_mono _ (by omega) hc)
      (opSet_mul (opSet_add (opSet_mono _ (by omega) hb)
        (opSet_mul (opSet_mono _ (by omega) ha) cr)) (opSet_mono _ (by omega) cr))
  · refine ⟨a/tauSlope x y z/e, (b+a*r-a*tauIntercept x y z/tauSlope x y z)/e,?_⟩
    simp only [l,lin,inv_U_X,map_div₀,map_mul,map_sub,map_add]
    ring
  · have t := inv_U_X_mem h hx hy hz
    have term := opSet_mul (opSet_mono _ (Nat.le_add_right n 7) ha) t
    have add := opSet_add (opSet_mono _ (Nat.le_add_right n 3) hb)
      (opSet_mul (opSet_mono _ (Nat.le_add_right n 2) ha) cr)
    exact opSet_mono _ (by omega : n+10 ≤ n+12) (opSet_div
      (opSet_add term (opSet_mono _ (by omega) add)) (opSet_mono _ (by omega) ce))
  · rw [gT_apply,gT_zero,add_sub_cancel_left,h.linear_side]
    simp only [l,quad,map_add,map_mul,map_div₀,C_fixed,AlgEquiv.apply_symm_apply]
    have ne : C e ≠ 0 := (map_ne_zero _).mpr h.ell_ne
    change _ + C e * (X-C r) * (_ / C e) = _
    field_simp
    ring

#print axioms quadratic_chart
end ConcreteF.LinearChild
