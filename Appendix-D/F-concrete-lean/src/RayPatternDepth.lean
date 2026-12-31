import RayPatternCount

/-! A common scalar depth suffices for every candidate in the finite ray test. -/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw ConcreteF.RayMatrix
open RationalSections.Compactness
noncomputable section
namespace ConcreteF.RayPattern

variable {k : Type*} [Field k] {w : k} {d d' : ℕ} {x y : k}

def Cheap (w : k) (d : ℕ) (x : k) := RatFunc.C x ∈ opSet w d

theorem Cheap.rise (hx : Cheap w d x) (h : d ≤ d') : Cheap w d' x :=
  opSet_mono w h hx

theorem Cheap.add (hx : Cheap w d x) (hy : Cheap w d y) : Cheap w (d+1) (x+y) := by
  unfold Cheap; rw [map_add]; exact opSet_add hx hy

theorem Cheap.sub (hx : Cheap w d x) (hy : Cheap w d y) : Cheap w (d+1) (x-y) := by
  unfold Cheap; rw [map_sub]; exact opSet_sub hx hy

theorem Cheap.mul (hx : Cheap w d x) (hy : Cheap w d y) : Cheap w (d+1) (x*y) := by
  unfold Cheap; rw [map_mul]; exact opSet_mul hx hy

theorem Cheap.div (hx : Cheap w d x) (hy : Cheap w d y) : Cheap w (d+1) (x/y) := by
  unfold Cheap; rw [map_div₀]; exact opSet_div hx hy

theorem Cheap.neg (hx : Cheap w d x) : Cheap w (d+1) (-x) := by
  unfold Cheap; rw [map_neg]; exact opSet_neg hx

theorem Cheap.inv (hx : Cheap w d x) : Cheap w (d+1) (1/x) := by
  unfold Cheap; rw [one_div,map_inv₀]; exact opSet_inv hx

theorem cheap_zero (w : k) (d : ℕ) : Cheap w d 0 := by
  unfold Cheap; rw [map_zero]; exact opSet_zero w d

theorem cheap_one (w : k) (d : ℕ) : Cheap w d 1 := by
  unfold Cheap; rw [map_one]; exact opSet_one w d

variable {c h i r r' s z : k} {e : k×k}

theorem inc_cheap (hx : Cheap w d e.1) (hy : Cheap w d e.2)
    (hr : Cheap w d r) (hr' : Cheap w d r') : Cheap w (d+4) (inc e (r'-r)) :=
  ((hr'.sub hr).rise (by omega : d+1 ≤ d+3)).mul (hx.inv.sub hy.inv).inv

theorem ready_ops (hh : Cheap w d h) (hc : Cheap w d c)
    (hi : Cheap w d i) (hr : Cheap w d r) (hr' : Cheap w d r')
    (hx : Cheap w d e.1) (hy : Cheap w d e.2) (hs : Cheap w d s) (hz : Cheap w d z) :
    Ready (opSet w (d+9)) h c i (inc e (r'-r)) (1/e.1) (1/e.2) r r' s z := by
  have hu : axis c ∈ opSet w (d+1) := opSet_sub (opSet_X w d) hc
  have hv : dir c i ∈ opSet w (d+3) :=
    opSet_add (opSet_one w (d+2)) (opSet_mul (hi.rise (Nat.le_succ _)) hu)
  have ha := inc_cheap hx hy hr hr'
  have hp := hx.inv.rise (by omega : d+1 ≤ d+4)
  have hq := hy.inv.rise (by omega : d+1 ≤ d+4)
  have h₁ := (ha.mul hq).div (hs.rise (by omega))
  have h₂ := (ha.mul hp).div (hs.rise (by omega))
  constructor
  · have ct := ((hh.mul hs).rise (by omega : d+1 ≤ d+6)).div
      ((ha.mul hp).mul (hq.rise (by omega)))
    exact opSet_mono w (by omega : d+8 ≤ d+9)
      (opSet_mul ct (opSet_mono w (by omega : d+1 ≤ d+7) hu))
  · have ct := (hh.mul hs).div (hr.mul hr')
    exact opSet_mono w (by omega : d+4 ≤ d+9)
      (opSet_mul (ct.rise (by omega : d+2 ≤ d+3)) hv)
  · exact h₁.rise (by omega)
  · exact h₂.rise (by omega)
  · have a := (h₂.sub h₁).mul (hz.rise (by omega))
    exact (h₁.rise (by omega : d+6 ≤ d+8)).add a

/-- The additional affine change required of Z has input depth d+4. -/
theorem phi_change {Z : Law k} {ε : ℝ}
    (aff : ∀ a b : k, a ≠ 0 → Cheap w (d+4) a → Cheap w (d+4) b →
      Change Z ε (fun t => a*t+b))
    (hi : Cheap w d i) (hr : Cheap w d r) (hr' : Cheap w d r')
    (in0 : i ≠ 0) (rn : r ≠ 0) (rn' : r' ≠ 0) (ne : r ≠ r') :
    Change Z ε (phi i r r') := by
  have hs : Cheap w (d+2) (i*(r-r')) :=
    (hi.rise (Nat.le_succ _)).mul (hr.sub hr')
  have hz : i*(r-r')/(r*r') ≠ 0 := div_ne_zero
    (mul_ne_zero in0 (sub_ne_zero.mpr ne)) (mul_ne_zero rn rn')
  rw [show phi i r r' = (fun t => i*(r-r')/(r*r')*t+i*r'/(r*r')) by
      funext t; unfold phi; ring]
  exact aff _ _ hz ((hs.div ((hr.mul hr').rise (by omega))).rise (by omega))
    (((hi.mul hr').div (hr.mul hr')).rise (by omega))

theorem painted {J : Type*} [Fintype J] {S : Finset (RatFunc k)}
    {wt : J → ℝ} {χ : J → RatFunc k → Fin 4} (law : ArrayLaw S wt χ)
    (p : Paint) : ArrayLaw S wt (fun j => p.val ∘ χ j) := by
  intro t ht
  have a (j : J) : seen t (p.val ∘ χ j) = seen t (χ j) :=
    propext (paint_iff _ _ _)
  simp only [a]
  exact law t ht

#print axioms ready_ops
#print axioms phi_change
#print axioms painted
end ConcreteF.RayPattern
