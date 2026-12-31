import RayMatrixEndpoints

/-!
# The density seen by the ratio kernel

First use the accepted dilation of Z for each value of H. Introduce
the common R-draw by dilating both X and H. Finally compare the average
of the absolute deviation with the unshifted flatness test on Z.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {k : Type*} [Field k] {X H Z R : Law k} {f ξ : k → ℝ} {r h x : k}
    {δ c ε : ℝ}

def ratioKernel (ξ : k → ℝ) (h z : k) := if h = 0 then 0 else ξ (z/h)

theorem ratio_unit (hξ : UnitBound ξ) : Kernel (ratioKernel ξ) := by
  intro h z
  unfold ratioKernel
  split
  · simp
  exact hξ _

theorem ratio_hom (ξ : k → ℝ) : Homogeneous (ratioKernel ξ) := by
  intro r hr h z
  by_cases zero : h = 0
  · simp [ratioKernel,zero]
  simp [ratioKernel,zero,hr,mul_div_mul_left _ _ hr]

theorem ratio_average (hξ : UnitBound ξ) (hf : UnitBound f)
    (th : Scale Z ε h) (nh : h ≠ 0) :
    |Z.avg (fun z => ξ z * f (h*z)) - op Z (ratioKernel ξ) f h| ≤ ε := by
  have b : UnitBound (fun z => ratioKernel ξ h z * f z) := by
    intro z
    rw [abs_mul]
    exact mul_le_one₀ (ratio_unit hξ h z) (abs_nonneg _) (hf z)
  have a := th _ b
  simpa only [op,ratioKernel,if_neg nh,mul_div_cancel_left₀ _ nh] using a

theorem scale_joint (th : Scale H ε r) (tx : Scale X ε r)
    (g : k → k → ℝ) (hg : ∀ h x, |g h x| ≤ 1) :
    |H.avg (fun h => X.avg (fun x => g (r*h) (r*x))) -
      H.avg (fun h => X.avg (g h))| ≤ 2*ε := by
  have a : |H.avg (fun h => X.avg (fun x => g (r*h) (r*x))) -
      H.avg (fun h => X.avg (g (r*h)))| ≤ ε :=
    avg_diff H (fun h _ => tx (g (r*h)) (hg _))
  have b := th (fun h => X.avg (g h)) (fun h => X.avg_abs_le (fun x _ => hg h x))
  exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans_eq (two_mul _).symm)

theorem insert_R (X H : Law k) (hf : UnitBound f)
    (hr : ∀ r ∈ R.support, Scale H ε r) (xr : ∀ r ∈ R.support, Scale X ε r)
    (z : k) :
    |H.avg (fun h => X.avg (fun x => smoothed R f (h*z+x))) -
      H.avg (fun h => X.avg (fun x => f (h*z+x)))| ≤ 2*ε := by
  let g := fun h x => f (h*z+x)
  have q : |R.avg (fun r => H.avg (fun h => X.avg (fun x => g (r*h) (r*x)))) -
      H.avg (fun h => X.avg (g h))| ≤ 2*ε := by
    rw [← R.avg_const (H.avg (fun h => X.avg (g h)))]
    exact avg_diff R (fun r pr => scale_joint (hr r pr) (xr r pr) g (fun _ _ => hf _))
  rw [R.swap H] at q
  simp only [R.swap X,g,mul_assoc,← mul_add] at q
  exact q

def joint (H Z X : Law k) (ξ f : k → ℝ) :=
  H.avg (fun h => Z.avg (fun z => ξ z * X.avg (fun x => f (h*z+x))))

theorem joint_error (hξ : UnitBound ξ) (hf : UnitBound f)
    (hr : ∀ r ∈ R.support, Scale H ε r) (xr : ∀ r ∈ R.support, Scale X ε r) :
    |joint H Z X ξ (smoothed R f) - joint H Z X ξ f| ≤ 2*ε := by
  unfold joint
  rw [H.swap Z,H.swap Z]
  refine avg_diff Z fun z _ => ?_
  rw [H.mul_avg,H.mul_avg,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hξ z)).trans (insert_R X H hf hr xr z)

theorem scale_flat (flat : Flat Z R f c δ) (pos : 0 < δ) (hf : Binary f)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (th : Scale Z (δ^2) h) (tx : Trans Z (δ^2) x) :
    Z.avg (fun z => |smoothed R f (h*z+x)-c|) ≤ δ+2*δ^2 := by
  let g := fun z => |smoothed R f z - c|
  have hg : UnitBound g := by
    intro z
    have l : 0 ≤ smoothed R f z := R.avg_nonneg fun _ _ => (hf.range _).1
    have u : smoothed R f z ≤ 1 := R.avg_le fun _ _ => (hf.range _).2
    rw [show g z = _ from rfl,abs_abs,abs_le]
    constructor <;> linarith only [l,u,hc.1,hc.2]
  have a := (abs_le.mp (tx g hg)).2
  have b := (abs_le.mp (th (fun z => g (z+x)) (fun _ => hg _))).2
  have base : Z.avg g ≤ δ := flat.near pos
  change Z.avg (fun z => g (h*z+x)) ≤ _
  linarith only [a,b,base]

theorem joint_flat (hξ : UnitBound ξ) (flat : Flat Z R f c δ) (pos : 0 < δ)
    (hf : Binary f) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (zh : ∀ h ∈ H.support, Scale Z (δ^2) h)
    (zx : ∀ x ∈ X.support, Trans Z (δ^2) x) :
    |joint H Z X ξ (smoothed R f) - c*Z.avg ξ| ≤ δ+2*δ^2 := by
  unfold joint
  rw [← H.avg_const (c*Z.avg ξ)]
  refine avg_diff H fun h ph => ?_
  simp only [← X.mul_avg]
  rw [Z.swap X,← X.avg_const (c*Z.avg ξ)]
  refine avg_diff X fun x px => ?_
  rw [mul_comm c,← Z.avg_mul,← Z.avg_sub]
  refine (avg_abs Z _).trans ((Z.avg_mono fun z _ => ?_).trans
    (scale_flat flat pos hf hc (zh h ph) (zx x px)))
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hξ z)

set_option maxHeartbeats 700000 in
theorem main_density (hξ : UnitBound ξ) (flat : Flat Z R f c δ) (pos : 0 < δ)
    (hf : Binary f) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (zh : ∀ h ∈ H.support, Scale Z (δ^2) h)
    (zx : ∀ x ∈ X.support, Trans Z (δ^2) x)
    (hr : ∀ r ∈ R.support, Scale H (δ^2) r)
    (xr : ∀ r ∈ R.support, Scale X (δ^2) r) :
    c * Z.avg ξ ≤ H.avg (op Z (ratioKernel ξ) (mean X f)) + (δ+5*δ^2) := by
  have a := (abs_le.mp (joint_flat hξ flat pos hf hc zh zx)).1
  have b := (abs_le.mp (joint_error (Z := Z) hξ hf.unit hr xr)).2
  have t : |joint H Z X ξ f - H.avg (op Z (ratioKernel ξ) (mean X f))| ≤ δ^2 := by
    unfold joint
    apply avg_diff H
    intro h ph
    have q := ratio_average (f := mean X f) hξ (mean_unit X hf.unit) (zh h ph) (H.nz h ph)
    unfold mean at q ⊢
    exact q
  linarith only [a,b,(abs_le.mp t).2]

#print axioms main_density
end ConcreteF.RayMatrix
