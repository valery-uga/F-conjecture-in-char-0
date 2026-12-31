import QuadraticShift

/-!
# Transversality and depth after quadratic cancellation

The constant term relative to the supporting direction is nonzero.
The hypothesis on r excludes both signs and is enforced when the
samples for a return are chosen.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.SecondChart
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Quadratic

variable {k : Type*} [Field k] {x y z : Pt k} {r : kˣ} {w : k} {n : ℕ}

theorem varying (h : Good x y z) : Varies (sec z-sec y) := by
  rintro ⟨c,eq⟩
  rw [h.linear_side] at eq
  have ne : C (ell y z) ≠ 0 := (map_ne_zero _).mpr h.ell_ne
  apply (variable_varies (k:=k))
  refine ⟨c/ell y z + SecondChart.shift y z,?_⟩
  rw [map_add,map_div₀,←eq,mul_div_cancel_left₀ _ ne,sub_add_cancel]

theorem off (h : Good x y z) (sign : r.val^2 ≠ 1) :
    ¬runs 0 (sec z-sec y) (q x y z + back y z r (q x y z)) := by
  rintro ⟨s,eq⟩
  rw [residual h,zero_add] at eq
  let c := (r.val^2-1)*offset x y z
  let l := (1-r.val)*(pole x y z-ratio x y z)
  have e : C c = C (s-l)*(sec z-sec y) := by
    rw [map_sub,sub_mul]
    exact eq_sub_of_add_eq eq
  have nz : C (s-l) ≠ 0 := left_ne_zero_of_mul
    (e.symm.trans_ne ((map_ne_zero _).mpr (mul_ne_zero (sub_ne_zero.mpr sign) h.off)))
  apply varying h
  refine ⟨c/(s-l),?_⟩
  rw [map_div₀,e,mul_div_cancel_left₀ _ nz]

theorem linear (h : Good x y z) (r : kˣ) :
    isSection (q x y z + back y z r (q x y z)) := by
  rw [residual h]
  have l (a : Pt k) : isSection (sec a) := ⟨_,_,rfl⟩
  have c (a : k) : isSection (C a) := ⟨0,a,by simp [lin]⟩
  exact (c _).add (((l z).sub (l y)).scale _)

theorem short (h : Good x y z) (hx : Bdd w n x) (hy : Bdd w n y)
    (hz : Bdd w n z) (hr : C r.val ∈ opSet w n) :
    q x y z + back y z r (q x y z) ∈ opSet w (n+7) := by
  rw [residual h,map_mul,map_mul,map_sub,map_sub,map_sub,map_one,sq,map_mul]
  have h1 : C r.val * C r.val - 1 ∈ opSet w (n+2) :=
    opSet_sub (opSet_mul hr hr) (opSet_one _ _)
  have h2 := opSet_sub (pole_mem hx hy hz)
    (opSet_mono _ (Nat.le_succ _) (ratio_mem hx hy hz))
  have h3 := opSet_mul (opSet_mono _ (by omega : n+1 ≤ n+4) (opSet_sub (opSet_one _ _) hr)) h2
  exact opSet_add (opSet_mono _ (Nat.le_succ _) (opSet_mul
    (opSet_mono _ (by omega) h1) (offset_mem hx hy hz)))
    (opSet_mul h3 (opSet_mono _ (by omega) (side_mem hy hz)))

#print axioms off
#print axioms linear
#print axioms short
end ConcreteF.Quadratic
