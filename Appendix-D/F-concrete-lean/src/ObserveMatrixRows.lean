import ObserveOffset

/-! Express the rows relative to their three original anchors. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Fluct
open RatFunc (C)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1200000
variable {k : Type*} [Field k] {σ r : k}

def alpha (r : k) := 2-2*r^2
def beta (r : k) := 1-1/r
def gamma (r : k) := alpha r + beta r + (r-1)

theorem row_eq (x y z u : RatFunc k) (ne : σ ≠ 0) (hr : r ≠ 0) :
    let H := z+u-y
    let q := anchorMatrix x y (z+u) σ
    q.row r = (y+C (alpha r)*H,z+u+C (beta r)*H,
      x+C (r-1)*(x-y)+C (gamma r)*H) := by
  have p : C σ ≠ 0 := (map_ne_zero _).mpr ne
  have l : C r ≠ 0 := (map_ne_zero _).mpr hr
  simp only [anchorMatrix,Quartet.row,RationalSections.FourShifts.first,
    RationalSections.FourShifts.second,RationalSections.FourShifts.third,alpha,beta,gamma,
    map_add,map_sub,map_div₀,map_neg,map_one,map_ofNat,map_mul,map_pow]
  ext <;> field_simp <;> ring

theorem ratio_small (V : AbsoluteValue k ℝ) {t : ℝ}
    (h : V (r-1) ≤ t) (lo : t ≤ 1/2) :
    V (alpha r) ≤ 6*t ∧ V (beta r) ≤ 2*t ∧ V (gamma r) ≤ 9*t := by
  have nn := (V.nonneg _).trans h
  have two := near_two V h (by linarith)
  have rev := near_flip V h
  have half : 1/2 ≤ V r := by
    have a := V.add_le (1-r) r
    rw [sub_add_cancel,map_one] at a
    linarith only [rev,lo,a]
  have ne : r ≠ 0 := by intro eq; rw [eq,map_zero] at half; norm_num at half
  have a : V (alpha r) ≤ 6*t := by
    rw [show alpha r = 2*(1-r*r) by unfold alpha; ring,map_mul]
    have cap : V (2:k) ≤ 2 := by simpa only [one_add_one_eq_two,map_one] using V.add_le 1 1
    exact (mul_le_mul cap (near_product V h (by linarith) rev) (V.nonneg _) (by norm_num)).trans_eq (by ring)
  have b : V (beta r) ≤ 2*t := by
    have l : V (beta r)*V r ≤ t := by
      rw [← map_mul,beta,sub_mul,one_mul,div_mul_cancel₀ _ ne]
      exact h
    nlinarith only [l,half,V.nonneg (beta r)]
  exact ⟨a,b,((V.add_le _ _).trans (add_le_add ((V.add_le _ _).trans
    (add_le_add a b)) h)).trans_eq (by ring)⟩

#print axioms row_eq
#print axioms ratio_small
end ConcreteF.Windows.Observe
