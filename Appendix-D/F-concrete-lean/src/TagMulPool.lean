import TagEnvelope

/-! Pools for the two commuting homotheties in the parent and child.
Two halvings per step suffice for multiplication of near-units. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open RationalSections.Localization (placeNorm)
noncomputable section
namespace ConcreteF.JointWindow
set_option maxHeartbeats 800000
set_option maxRecDepth 4400

variable {S : Places} {v : ℝ} {d N j : ℕ} {D : Groundˣ → Posn Ground}

def multPool (S : Places) (v : ℝ) (d N j : ℕ) (D : Groundˣ → Posn Ground) :=
  extMul D S (span v (2*N) (2*j)) (cost d j)

theorem mult_one (h : D 1 = 1) (hv : 0 < v) (S : Places) (d N j : ℕ) :
    1 ∈ multPool S v d N j D := by
  refine extMul_mem.mpr ⟨1,by rw [Units.val_one,map_one]; exact opSet_one _ _,?_,h⟩
  intro a _
  rw [Units.val_one,sub_self,map_zero]
  exact ((inner_pos hv _).trans_le (span_low hv _ _)).le

theorem mult_step (mul : ∀ a b, D (a*b) = D a * D b) (hv : 0 < v) (top : v ≤ 1)
    (hj : j < N) {x y : Posn Ground} (hx : x ∈ multPool S v d N j D)
    (hy : y ∈ multPool S v d N j D) : x*y ∈ multPool S v d N (j+1) D := by
  obtain ⟨a,ma,wa,rfl⟩ := extMul_mem.mp hx
  obtain ⟨b,mb,wb,rfl⟩ := extMul_mem.mp hy
  refine extMul_mem.mpr ⟨a*b,?_,?_,mul a b⟩
  · rw [Units.val_mul,map_mul]
    exact opSet_mono _ (by unfold cost; omega) (opSet_mul ma mb)
  intro p hp
  have bound := span_hi hv (by omega : 2*j ≤ 2*N)
  have aa := (placeNorm p).add_le (a.val-1) 1
  rw [sub_add_cancel,map_one] at aa
  have le : placeNorm p a.val ≤ 2 := by linarith only [aa,wa p hp,bound,top]
  rw [Units.val_mul,show a.val*b.val-1 = a.val*(b.val-1)+(a.val-1) by ring,
    show 2*(j+1) = 2*j+1+1 by omega,span_step,span_step]
  refine ((placeNorm p).add_le _ _).trans ?_
  rw [map_mul]
  have m := mul_le_mul le (wb p hp) ((placeNorm p).nonneg _) (by norm_num)
  linarith only [m,wa p hp,(placeNorm p).nonneg (a.val-1)]

theorem mult_small (hv : 0 < v) (S : Places) (d N j : ℕ) (D : Groundˣ → Posn Ground) :
    extMul D S (inner v (2*N)) d ⊆ multPool S v d N j D := by
  intro u hu
  obtain ⟨a,ma,wa,rfl⟩ := extMul_mem.mp hu
  exact extMul_mem.mpr ⟨a,opSet_mono _ (Nat.le_add_right _ _) ma,fun p hp =>
    (wa p hp).trans (span_low hv _ _),rfl⟩

#print axioms mult_step
end ConcreteF.JointWindow
