import FRMomEnergyLaw

/-! # Probability on distinct nonzero scalar values -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.RayLaw

structure Law (k : Type*) [Zero k] where
  support : Finset k
  p : ↥support → ℝ
  law : IsLaw p
  nz : ∀ a ∈ support, a ≠ 0

namespace Law
variable {k : Type*} [Zero k] (L : Law k)

def avg (f : k → ℝ) := wgt L.p (fun i => f i.val)

theorem avg_const (a : ℝ) : L.avg (fun _ => a) = a := L.law.const a

theorem avg_mono {f g : k → ℝ} (h : ∀ x ∈ L.support, f x ≤ g x) : L.avg f ≤ L.avg g :=
  wgt_mono L.law.nn (fun i => h i.val i.property)

theorem avg_le {f : k → ℝ} {b : ℝ} (h : ∀ x ∈ L.support, f x ≤ b) : L.avg f ≤ b :=
  L.law.le (fun i => h i.val i.property)

theorem avg_nonneg {f : k → ℝ} (h : ∀ x ∈ L.support, 0 ≤ f x) : 0 ≤ L.avg f :=
  wgt_nn L.law.nn (fun i => h i.val i.property)

theorem avg_abs_le {f : k → ℝ} {b : ℝ} (h : ∀ x ∈ L.support, |f x| ≤ b) :
    |L.avg f| ≤ b := by
  refine abs_le.mpr ⟨?_,L.avg_le fun x hx => (abs_le.mp (h x hx)).2⟩
  exact (L.avg_const (-b)).symm.le.trans (L.avg_mono fun x hx => (abs_le.mp (h x hx)).1)

theorem avg_add (f g : k → ℝ) : L.avg (fun x => f x+g x) = L.avg f+L.avg g :=
  wgt_add _ _ _

theorem avg_sub (f g : k → ℝ) : L.avg (fun x => f x-g x) = L.avg f-L.avg g := by
  simp only [avg,wgt,mul_sub,Finset.sum_sub_distrib]

theorem avg_mul (f : k → ℝ) (a : ℝ) : L.avg (fun x => f x*a) = L.avg f*a := by
  simp only [avg,wgt,Finset.sum_mul,mul_assoc]

theorem mul_avg (a : ℝ) (f : k → ℝ) : L.avg (fun x => a*f x) = a*L.avg f := by
  simp only [avg,wgt,Finset.mul_sum,mul_left_comm (L.p _) a]

theorem swap (M : Law k) (f : k → k → ℝ) :
    L.avg (fun x => M.avg (f x)) = M.avg (fun y => L.avg (fun x => f x y)) :=
  TriEnergy.swap L.p M.p (fun i j => f i.val j.val)

theorem congr {f g : k → ℝ} (h : ∀ x ∈ L.support, f x = g x) : L.avg f = L.avg g :=
  wgt_congr _ (fun i => h i.val i.property)

end Law
end ConcreteF.RayLaw
