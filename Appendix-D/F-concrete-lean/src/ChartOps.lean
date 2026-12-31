import ChartPlanes
import MarksOps

/-!
# Arithmetic depth of the two changes of chart

No choice of a color, group position or measure is made here. All the
bounds refer to opSet with the original generator w.
-/

open RationalSections RationalSections.LabelHeight
open scoped Classical
noncomputable section
namespace ConcreteF.SecondChart

variable {k : Type*} [Field k] {w : k} {m n d e : ℕ}
variable {R : RatFunc k} {x y z : k × k}

def Bdd (w : k) (n : ℕ) (x : k × k) :=
  RatFunc.C x.1 ∈ opSet w n ∧ RatFunc.C x.2 ∈ opSet w n

private theorem up (r : R ∈ opSet w n) (le : n ≤ d) : R ∈ opSet w d :=
  opSet_mono w le r

theorem Bdd.mono (hx : Bdd w n x) (le : n ≤ d) : Bdd w d x :=
  ⟨up hx.1 le, up hx.2 le⟩

/-- A substitution increases the depth by at most the depth of its value on X. -/
theorem subst_mem (σ : RatFunc k ≃ₐ[k] RatFunc k) (v : σ RatFunc.X ∈ opSet w n)
    (r : R ∈ opSet w e) : σ R ∈ opSet w (n+e) := by
  induction e generalizing R with
  | zero =>
    simp only [opSet,Finset.mem_insert,Finset.mem_singleton] at r
    rcases r with rfl | rfl | rfl | rfl
    · rw [map_zero]; exact opSet_zero _ _
    · rw [map_one]; exact opSet_one _ _
    · exact v
    · rw [←RatFunc.algebraMap_eq_C,σ.commutes,RatFunc.algebraMap_eq_C]
      exact opSet_C _ _
  | succ e ih =>
    rw [mem_opSet_succ] at r
    rcases r with a | ⟨_,a,_,b,rfl⟩ | ⟨_,a,_,b,rfl⟩ | ⟨_,a,_,b,rfl⟩ | ⟨_,a,_,b,rfl⟩
    · exact up (ih a) (Nat.le_succ _)
    · rw [map_add]; exact opSet_add (ih a) (ih b)
    · rw [map_sub]; exact opSet_sub (ih a) (ih b)
    · rw [map_mul]; exact opSet_mul (ih a) (ih b)
    · rw [map_div₀]; exact opSet_div (ih a) (ih b)

theorem C_fixed (σ : RatFunc k ≃ₐ[k] RatFunc k) (a : k) :
    σ (RatFunc.C a) = RatFunc.C a := by
  rw [← RatFunc.algebraMap_eq_C,σ.commutes]

theorem lin_mem {a b : k} (ha : RatFunc.C a ∈ opSet w n) (hb : RatFunc.C b ∈ opSet w n) :
    lin a b ∈ opSet w (n+2) :=
  opSet_add (opSet_mul ha (opSet_X w _)) (up hb (Nat.le_succ _))

theorem Bdd.sec_mem (hx : Bdd w n x) : sec x ∈ opSet w (n+2) :=
  lin_mem hx.1 hx.2

theorem subst_sec_mem (σ : RatFunc k ≃ₐ[k] RatFunc k) (v : σ RatFunc.X ∈ opSet w n)
    (hx : Bdd w n x) : σ (sec x) ∈ opSet w (n+2) := by
  rw [sec,lin,map_add,map_mul,C_fixed,C_fixed]
  exact opSet_add (opSet_mul hx.1 v) (up hx.2 (Nat.le_succ _))

theorem ell_mem (hy : Bdd w n y) (hz : Bdd w n z) :
    RatFunc.C (ell y z) ∈ opSet w (n+1) := by
  rw [ell,map_sub]
  exact opSet_sub hz.1 hy.1

theorem side_mem (hy : Bdd w n y) (hz : Bdd w n z) :
    sec z - sec y ∈ opSet w (n+3) := opSet_sub hz.sec_mem hy.sec_mem

theorem shift_mem (hy : Bdd w n y) (hz : Bdd w n z) :
    RatFunc.C (shift y z) ∈ opSet w (n+2) := by
  rw [shift,map_div₀,map_sub]
  exact opSet_div (opSet_sub hy.2 hz.2) (ell_mem hy hz)

theorem ratio_mem (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    RatFunc.C (ratio x y z) ∈ opSet w (n+2) := by
  rw [ratio,map_div₀,map_sub]
  exact opSet_div (opSet_sub hx.1 hy.1) (ell_mem hy hz)

theorem pole_mem (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    RatFunc.C (pole x y z) ∈ opSet w (n+3) := by
  rw [pole,map_sub,map_one]
  exact opSet_sub (opSet_one w _) (ratio_mem hx hy hz)

theorem offset_mem (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    RatFunc.C (offset x y z) ∈ opSet w (n+4) := by
  rw [offset,map_sub,map_mul,map_sub,map_sub]
  exact opSet_sub (up (opSet_sub hx.2 hy.2) (by omega))
    (opSet_mul (ratio_mem hx hy hz) (up (opSet_sub hz.2 hy.2) (Nat.le_succ _)))

theorem tauSlope_mem (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    RatFunc.C (tauSlope x y z) ∈ opSet w (n+5) := by
  rw [tauSlope,map_div₀,map_mul,map_sub]
  exact opSet_div (opSet_mul (pole_mem hx hy hz) (up (opSet_sub hx.1 hy.1) (by omega)))
    (offset_mem hx hy hz)

theorem tauIntercept_mem (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    RatFunc.C (tauIntercept x y z) ∈ opSet w (n+5) := by
  rw [tauIntercept,map_div₀,map_mul,map_sub]
  exact opSet_div (opSet_mul (pole_mem hx hy hz) (up (opSet_sub hx.2 hy.2) (by omega)))
    (offset_mem hx hy hz)

theorem tau_mem (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    tau x y z ∈ opSet w (n+7) :=
  lin_mem (tauSlope_mem hx hy hz) (tauIntercept_mem hx hy hz)

theorem fourth_mem (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    fourth x y z ∈ opSet w (n+9) :=
  opSet_add (up hy.sec_mem (by omega))
    (opSet_mul (up (side_mem hy hz) (by omega)) (tau_mem hx hy hz))

theorem poleLabel_mem {c a b : k} (hc : RatFunc.C c ∈ opSet w n)
    (ha : RatFunc.C a ∈ opSet w n) (hb : RatFunc.C b ∈ opSet w n) :
    poleLabel c a b ∈ opSet w (n+3) :=
  opSet_add (up ha (by omega)) (opSet_div (up hb (Nat.le_succ _))
    (opSet_sub (opSet_X w _) hc))

theorem displaced_mem {c : k} (hc : RatFunc.C c ∈ opSet w n) :
    displaced c ∈ opSet w (n+3) := by
  rw [displaced,map_sub,map_one]
  exact opSet_div (opSet_mul (opSet_sub (opSet_one w _) hc) (opSet_X w _))
    (up (opSet_sub (opSet_X w _) hc) (Nat.le_succ _))

theorem inv_U_X (h : Good x y z) :
    (U h).symm RatFunc.X =
    (RatFunc.X - RatFunc.C (tauIntercept x y z)) / RatFunc.C (tauSlope x y z) := by
  apply (U h).injective
  rw [AlgEquiv.apply_symm_apply,map_div₀,map_sub,C_fixed,C_fixed,U_X,tau,lin,
    add_sub_cancel_right,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr h.tauSlope_ne)]

variable (h : Good x y z) (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z)

include hx hy hz

theorem U_X_mem : U h RatFunc.X ∈ opSet w (n+7) := by
  rw [U_X]; exact tau_mem hx hy hz

theorem inv_U_X_mem : (U h).symm RatFunc.X ∈ opSet w (n+7) := by
  rw [inv_U_X]
  exact opSet_div (opSet_sub (opSet_X w _) (tauIntercept_mem hx hy hz))
    (up (tauSlope_mem hx hy hz) (Nat.le_succ _))

theorem gT_mem (r : R ∈ opSet w e) :
    gT h R ∈ opSet w (n+e+9) := by
  rw [gT_apply]
  have m := subst_mem _ (U_X_mem h hx hy hz) r
  exact opSet_add (up hy.sec_mem (by omega))
    (opSet_mul (up (side_mem hy hz) (by omega)) (up m (by omega)))

theorem gT_inv_mem (r : R ∈ opSet w e) :
    (gT h).symm R ∈ opSet w (n+e+11) := by
  rw [gT_inv,map_div₀,map_sub,map_sub]
  have v := inv_U_X_mem h hx hy hz
  have hv := subst_mem _ v r
  have sy := subst_sec_mem _ v (hy.mono (Nat.le_add_right n 7))
  have sz := subst_sec_mem _ v (hz.mono (Nat.le_add_right n 7))
  exact opSet_div (opSet_sub (up hv (by omega)) (up sy (by omega)))
    (opSet_sub (up sz (by omega)) (up sy (by omega)))

theorem dT_X_mem : dT h RatFunc.X ∈ opSet w (n+9) := by
  rw [dT_X]
  apply lin_mem
  · exact up (tauSlope_mem hx hy hz) (by omega)
  rw [map_add,map_mul]
  exact opSet_add (opSet_mul (tauSlope_mem hx hy hz) (up (shift_mem hy hz) (by omega)))
    (up (tauIntercept_mem hx hy hz) (Nat.le_succ _))

theorem dT_mem (r : R ∈ opSet w e) :
    dT h R ∈ opSet w (n+e+9) :=
  up (subst_mem _ (dT_X_mem h hx hy hz) r) (by omega)

omit hx in
theorem aT_mem (r : R ∈ opSet w e) :
    aT h R ∈ opSet w (n+e+6) := by
  rw [aT_apply]
  have m : V (-shift y z) RatFunc.X ∈ opSet w (n+4) := by
    rw [V_X,map_neg]
    exact opSet_add (opSet_X w _) (opSet_neg (shift_mem hy hz))
  exact opSet_add (up hy.sec_mem (by omega)) (opSet_mul (up (ell_mem hy hz) (by omega))
    (up (subst_mem _ m r) (by omega)))

#print axioms subst_mem
#print axioms fourth_mem
#print axioms gT_mem
#print axioms gT_inv_mem
#print axioms aT_mem
#print axioms dT_mem
end ConcreteF.SecondChart
