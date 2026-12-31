import RayMatrixDensity
import RayMatrixPair

/-!
# Gaining covered measure from one admissible pair

All endpoint choices come from the same stage. The atom at the one
forbidden second endpoint costs at most the affine-law error.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {k : Type*} [Field k] {T : ℕ → Law k} {X H Z R : Law k}
    {f ξ : k → ℝ} {x h : k} {δ η c : ℝ} {D M L m j : ℕ}

def gain (Z : Law k) (f ξ : k → ℝ) (e : k × k) :=
  Z.avg (fun z => ξ z * f (e.1+(e.2-e.1)*z))

def other (f : k → ℝ) (x h : k) := flag (f x ≠ f (h+x))

theorem other_one (bin : Binary f) (hx : f x = 1) : other f x = off (tau x f) := by
  ext h
  rcases bin (h+x) with e|e <;> simp [other,tau,off,hx,e]

theorem other_zero (bin : Binary f) (hx : f x = 0) : other f x = tau x f := by
  ext h
  rcases bin (h+x) with e|e <;> simp [other,tau,hx,e]

theorem gain_near (bin : Binary f) (hξ : UnitBound ξ) (nh : h ≠ 0)
    (zh : Scale Z (δ^2) h) (x : k) :
    op Z (ratioKernel ξ) (tau x f) h ≤ gain Z f ξ (x,h+x) + δ^2 := by
  have u : UnitBound (tau x f) := fun _ => bin.unit _
  have b := (abs_le.mp (ratio_average hξ u zh nh)).1
  have eq : gain Z f ξ (x,h+x) = Z.avg (fun z => ξ z * tau x f (h*z)) := by
    unfold gain
    refine Z.congr fun z _ => ?_
    rw [tau,add_sub_cancel_right,add_comm x]
  rw [eq]
  linarith only [b]

theorem form_upper (tests : Tests T H Z R δ M L) (bin : Binary f)
    (hξ : UnitBound ξ) (hj : j < L) (hx : x ∈ (T (j+1)).support)
    (bad : ∀ e, Allowed T H L e → f e.1 ≠ f e.2 → gain Z f ξ e < η^2) :
    form H Z (ratioKernel ξ) (tau x f) (other f x) ≤ η^2 + 2*δ^2 := by
  have bound (h) (hh : h ∈ H.support) :
      op Z (ratioKernel ξ) (tau x f) h * other f x h ≤
        (η^2+δ^2) + flag (h = -x) := by
    by_cases invalid : h = -x
    · rw [flag_true invalid]
      have t := op_bound Z (ratio_unit hξ) (a := tau x f) (B := 1)
        (fun _ => bin.unit _) h
      have p := mul_le_one₀ (abs_le.mp t).2 (show 0 ≤ other f x h from flag_nn _)
        (show other f x h ≤ 1 from flag_le _)
      linarith only [p,sq_nonneg η,sq_nonneg δ]
    rw [flag_false invalid,add_zero]
    by_cases opp : f x ≠ f (h+x)
    · rw [other,flag_true opp,mul_one]
      have ok : Allowed T H L (x,h+x) :=
        ⟨⟨j,hj,hx⟩,by simpa using hh,fun e => invalid (eq_neg_of_add_eq_zero_left e)⟩
      exact (gain_near bin hξ (H.nz h hh) (tests.zh h hh) x).trans
        (add_le_add (bad _ ok opp).le le_rfl)
    rw [other,flag_false opp,mul_zero]
    positivity
  have a := H.avg_mono bound
  rw [H.avg_add,H.avg_const] at a
  unfold form
  linarith only [a,tests.atom (-x)]

theorem select_gain (size : Sizes η δ D M L m) (tests : Tests T H Z R δ M L)
    (bin : Binary f) (low : 4*η ≤ c) (high : c ≤ 1-4*η)
    (flat : ∀ j < L, Flat (T (j+1)) R f c δ) (fz : Flat Z R f c δ)
    (hξ : UnitBound ξ) (large : η ≤ Z.avg ξ)
    (hj : j < L)
    (small : (T (j+1)).avg
      (err H Z (ratioKernel ξ) f (mean (T (j+1)) f)) ≤ 804*δ^2) :
    ∃ e, Allowed T H L e ∧ f e.1 ≠ f e.2 ∧ η^2 ≤ gain Z f ξ e := by
  by_contra! bad
  obtain ⟨x,hx,one,sx,y,hy,zero,sy⟩ := endpoints size bin low high
    (flat j hj) (tests.xr j hj) small
  have ux := form_upper tests bin hξ hj hx bad
  have uy := form_upper tests bin hξ hj hy bad
  rw [other_one bin one] at ux
  rw [other_zero bin zero] at uy
  have mid := form_lower bin (mean_unit (T (j+1)) bin.unit) (by positivity : 0 ≤ η^2/16) sx sy
  have hc : c ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> linarith only [low,high,size.eta_pos]
  have den := main_density hξ fz size.pos bin hc tests.zh (tests.stage j hj).zx
    tests.hr (tests.xr j hj)
  linarith only [ux,uy,mid,den,size.gain_cost low large]

variable [CharZero k]

theorem gain_exists (size : Sizes η δ D M L m) (tests : Tests T H Z R δ M L)
    (bin : Binary f) (low : 4*η ≤ c) (high : c ≤ 1-4*η)
    (flat : ∀ j < L, Flat (T (j+1)) R f c δ) (fz : Flat Z R f c δ)
    (hξ : UnitBound ξ) (large : η ≤ Z.avg ξ) :
    ∃ e, Allowed T H L e ∧ f e.1 ≠ f e.2 ∧ η^2 ≤ gain Z f ξ e := by
  obtain ⟨j,hj,t⟩ := choose_stage size tests bin.unit
  exact select_gain size tests bin low high flat fz hξ large hj
    (err_bound size.toCounts (tests.stage j hj) (ratio_unit hξ) (ratio_hom ξ) bin.unit t)

#print axioms gain_exists
end ConcreteF.RayMatrix
