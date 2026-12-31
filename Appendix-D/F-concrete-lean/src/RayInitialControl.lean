import RayInitialScalar
import RayCountHits

/-! Local profile controls (9) and their consequences for mean-square tests. -/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
open ConcreteF.RayMatrix (Scale UnitBound Binary Flat smoothed)
noncomputable section
namespace ConcreteF.RayInitial
variable {J k : Type*} [Field k] [Fintype J]

def noise (R Q B : Law k) (f : k → ℝ) (h : k) :=
  B.avg (fun x => (profile R f (h*x) - profile Q f h)^2)

def Control (μ : J → ℝ) (H R Q B : Law k) (E : J → Prop)
    (f : J → k → ℝ) (δ : ℝ) : Prop :=
  wgt (RayCount.joint μ H.p)
    (fun j => flag (E j.1) * noise R Q B (f j.1) j.2.val) ≤ 5*δ^8

def AtOne (μ : J → ℝ) (H R Q : Law k) (E : J → Prop)
    (f : J → k → ℝ) (δ : ℝ) : Prop :=
  wgt μ (fun j => flag (E j) * H.avg (drift R Q (f j))) ≤ 5*δ^8

variable {μ : J → ℝ} {H R Q B : Law k} {E : J → Prop}
    {f : J → k → ℝ} {δ η ω : ℝ} {a : k}

theorem joint_wgt (μ : J → ℝ) (H : Law k) (E : J → Prop) (g : J → k → ℝ) :
    wgt (RayCount.joint μ H.p) (fun i => flag (E i.1)*g i.1 i.2.val) =
       wgt μ (fun j => flag (E j)*H.avg (g j)) := by
  simp only [wgt,Law.avg,RayCount.joint,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Control.one (h : Control μ H R Q B E f δ)
    (atOne : ∀ r ∈ B.support, r = 1) : AtOne μ H R Q E f δ := by
  unfold Control at h
  unfold AtOne
  rw [← joint_wgt μ H E (fun i => drift R Q (f i))]
  convert h using 2
  apply funext
  intro i
  congr 1
  refine Eq.trans (B.avg_const _).symm (B.congr ?_)
  intro x hx
  rw [atOne _ hx,mul_one]
  rfl

theorem AtOne.complement (h : AtOne μ H R Q E f δ) :
    AtOne μ H R Q E (fun j x => 1-f j x) δ := by
  unfold AtOne at *
  convert h using 2
  apply funext
  intro i
  dsimp
  congr 1
  apply H.congr
  intro x _
  simp only [drift,profile,Law.avg_sub,Law.avg_const]
  ring

theorem noise_eq (R Q B : Law k) (f : k → ℝ) (h : k) :
    noise R Q B f h =
      B.avg (fun x => (smoothed R (fun y => f (h*y)) x-profile Q f h)^2) := by
  apply B.congr
  intro x _
  have e : profile R f (h*x) = smoothed R (fun y => f (h*y)) x := by
    apply R.congr
    intro r _
    rw [mul_assoc,mul_comm x r]
  rw [e]
  
theorem Control.fail (h : Control μ H R Q B E f δ) (nn : ∀ j, 0 ≤ μ j)
    (dp : 0 < δ) :
    mass (RayCount.joint μ H.p) (fun j => E j.1 ∧
      ¬ Flat B R (fun x => f j.1 (j.2.val*x)) (profile Q (f j.1) j.2.val) δ) ≤ 5*δ^6 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos dp)
  rw [show 5*δ^6 * δ^2 = 5*δ^8 by ring]
  change wgt _ (fun j => flag _) * _ ≤ _
  rw [← wgt_mul]
  apply le_trans _ h
  apply wgt_mono (RayCount.joint_nn μ H.p nn H.law.nn)
  intro i
  rw [flag_and,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (flag_nn _)
  by_cases e : Flat B R (fun x => f i.1 (i.2.val*x)) (profile Q (f i.1) i.2.val) δ
  · rw [flag_false (not_not.mpr e),zero_mul]
    exact B.avg_nonneg fun _ _ => sq_nonneg _
  · rw [flag_true e,one_mul,noise_eq]
    exact le_of_not_ge e

#print axioms Control.fail
end ConcreteF.RayInitial
