import ColorMenu

/-! Note P, weighted observations. Keep the factor ‖f‖ in every error
so summing over places does not cost the number of places. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 600000
variable {k : Type*} [Field k] {T : Table k} {f W X : T.Point → ℝ} {e u : ℝ}

def read (T : Table k) (f W X : T.Point → ℝ) := pair T (f*W) (f*X)

theorem moved (hf : FiniteVec T f) (hw : ∀ i, |W i| ≤ 1) (hx : ∀ i, |X i| ≤ 1)
    (g : Posn k) (dg : rootNorm T (shift T g f - f) ≤ e)
    (dw : rootNorm T (f * (shift T g W - W)) ≤ u) :
    |read T f W (shift T g X) - read T f W X| ≤ rootNorm T f * (u+2*e) := by
  let a := shift T g f
  let b := shift T g W
  let c := shift T g X
  have ha : FiniteVec T a := hf.shift g
  have hb : ∀ i, |b i| ≤ 1 := fun i => hw (T.act g⁻¹ i)
  have hc : ∀ i, |c i| ≤ 1 := fun i => hx (T.act g⁻¹ i)
  have err (V : T.Point → ℝ) (hv : ∀ i, |V i| ≤ 1) :
      rootNorm T (f*V-a*V) ≤ e := by
    rw [←sub_mul]
    refine (rootNorm_mul_bound T (hf.sub ha) hv).trans ?_
    rw [rootNorm_sub_comm]
    exact dg
  have d : rootNorm T (f*W-a*b) ≤ u+e := by
    refine (rootNorm_triangle T (hf.mul_right W) (hf.mul_right b) (ha.mul_right b)).trans
      (add_le_add ?_ (err b hb))
    rw [rootNorm_sub_comm,←mul_sub]
    exact dw
  have h1 := pair_le T ((hf.mul_right W).sub (ha.mul_right b)) (hf.mul_right c)
  have h2 := pair_le T (ha.mul_right b) ((hf.mul_right c).sub (ha.mul_right c))
  have l := h1.trans (mul_le_mul d (rootNorm_mul_bound T hf hc)
    (rootNorm_nn _ _) ((rootNorm_nn _ _).trans d))
  have r := h2.trans (mul_le_mul ((rootNorm_mul_bound T ha hb).trans_eq (rootNorm_shift T g f))
    (err c hc) (rootNorm_nn _ _) (rootNorm_nn _ _))
  rw [pair_sub_left T (hf.mul_right W) (ha.mul_right b)] at l
  rw [pair_sub_right T _ (hf.mul_right c) (ha.mul_right c)] at r
  unfold read
  rw [← pair_shift T g (f*W) (f*X)]
  change |pair T (f*W) (f*c) - pair T (a*b) (a*c)| ≤ _
  refine (abs_sub_le _ (pair T (a*b) (f*c)) _).trans ((add_le_add l r).trans_eq ?_)
  ring

#print axioms moved
end ConcreteF.Windows.Observe
