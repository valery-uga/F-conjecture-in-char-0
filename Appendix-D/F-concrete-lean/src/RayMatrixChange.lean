import RayMatrixDefs
import VecBasicMix

/-!
# Changes of the one-sided squared kernel norm

Costs are charged directly to the squared norm, using tests bounded
by one. The two independent matrix orientations will be added later.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {k : Type*} [Field k] {X H Z : Law k} {K : k → k → ℝ}
  {a b : k → ℝ} {x s r : k} {B ε : ℝ}

def Bounded (a : k → ℝ) (B : ℝ) := ∀ i, |a i| ≤ B

def tau (s : k) (a : k → ℝ) := fun w => a (w+s)
def sigma (r : k) (a : k → ℝ) := fun w => a (r*w)

def op (Z : Law k) (K : k → k → ℝ) (a : k → ℝ) (h : k) :=
  Z.avg (fun z => K h z * a z)

def opSq (H Z : Law k) (K : k → k → ℝ) (a : k → ℝ) :=
  H.avg (fun h => op Z K a h ^ 2)

def dSq (X H Z : Law k) (K : k → k → ℝ) (a : k → ℝ) :=
  X.avg (fun x => opSq H Z K (tau x a))

def Kernel (K : k → k → ℝ) : Prop := ∀ h, UnitBound (K h)

def Homogeneous (K : k → k → ℝ) : Prop :=
  ∀ r : k, r ≠ 0 → ∀ h z, K (r*h) (r*z) = K h z

theorem Change.bound {m : k → k} (test : Change X ε m) (pos : 0 < B)
    (ha : Bounded a B) : |X.avg (fun x => a (m x)) - X.avg a| ≤ B*ε := by
  let g := fun x => a x * B⁻¹
  have hg : UnitBound g := by
    intro x
    rw [show g x = a x/B by simp [g,div_eq_mul_inv],abs_div,abs_of_pos pos,
      div_le_one pos]
    exact ha x
  have t := test g hg
  simp only [g,X.avg_mul,← sub_mul,abs_mul,abs_of_pos (inv_pos.mpr pos)] at t
  rwa [← div_eq_mul_inv,div_le_iff₀ pos,mul_comm ε B] at t

theorem avg_abs (X : Law k) (a : k → ℝ) : |X.avg a| ≤ X.avg (fun x => |a x|) :=
  Tree.abs_wgt X.law _

theorem avg_square (X : Law k) (a : k → ℝ) : X.avg a ^ 2 ≤ X.avg (fun x => (a x)^2) :=
  X.law.square _

theorem avg_diff (X : Law k) (h : ∀ x ∈ X.support, |a x-b x| ≤ ε) :
    |X.avg a - X.avg b| ≤ ε := by
  rw [← X.avg_sub]
  exact X.avg_abs_le h

theorem avg_plus (X : Law k) (h : ∀ x ∈ X.support, a x ≤ b x + ε) :
    X.avg a ≤ X.avg b + ε := by
  rw [add_comm (X.avg b),← sub_le_iff_le_add,← X.avg_sub]
  exact X.avg_le (fun x hx => by linarith only [h x hx])

omit [Field k] in
theorem bounded_sub {a b : k → ℝ} (ha : UnitBound a) (hb : UnitBound b) :
    Bounded (a-b) 2 := fun x =>
  (abs_sub _ _).trans ((add_le_add (ha x) (hb x)).trans_eq (by norm_num))

theorem op_bound (Z : Law k) (hk : Kernel K) (ha : Bounded a B) (h : k) :
    |op Z K a h| ≤ B := by
  refine Z.avg_abs_le fun z _ => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hk h z)).trans (ha z)

theorem op_sub (Z : Law k) (K : k → k → ℝ) (a b : k → ℝ) (h : k) :
    op Z K (a-b) h = op Z K a h - op Z K b h := by
  simp only [op, Pi.sub_apply,mul_sub,Z.avg_sub]

theorem opSq_nn (H Z : Law k) (K : k → k → ℝ) (a : k → ℝ) : 0 ≤ opSq H Z K a :=
  H.avg_nonneg (fun _ _ => sq_nonneg _)

theorem opSq_bound (H Z : Law k) (hk : Kernel K) (ha : Bounded a 2) :
    |opSq H Z K a| ≤ 4 := by
  rw [abs_of_nonneg (opSq_nn H Z K a)]
  refine H.avg_le fun h _ => ?_
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (op_bound Z hk ha h) 2).trans_eq (by norm_num)

theorem dSq_trans (H Z : Law k) (hk : Kernel K) (ha : Bounded a 2)
    (test : Trans X ε s) :
    |dSq X H Z K (tau s a) - dSq X H Z K a| ≤ 4*ε := by
  have eq (x : k) : tau x (tau s a) = tau (x+s) a :=
    funext fun y => by simp only [tau,add_assoc]
  simp only [dSq,eq]
  exact Change.bound (a := fun x => opSq H Z K (tau x a)) test
    (by norm_num : (0:ℝ) < 4) (fun x => opSq_bound H Z hk (fun i => ha (i+x)))

theorem diff_square {u v d : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) (hd : |u-v| ≤ d) :
    |u^2-v^2| ≤ 4*d := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans
    ((add_le_add hu hv).trans_eq (by norm_num))) hd (abs_nonneg _) (by norm_num)

theorem scaled_op (hk : Kernel K) (hom : Homogeneous K) (ha : Bounded a 2)
    (hr : r ≠ 0) (test : Scale Z ε r) (x h : k) :
    |op Z K (tau x (sigma r a)) h - op Z K (tau (r*x) a) (r*h)| ≤ 2*ε := by
  let f := fun z => K (r*h) z * a (z+r*x)
  have bound : Bounded f 2 := by
    intro z
    rw [show f z = _ from rfl,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hk _ _)).trans (ha _)
  have t := Change.bound test (by norm_num : (0:ℝ) < 2) bound
  have e (z) : f (r*z) = K h z * tau x (sigma r a) z := by
    simp only [f,hom r hr,tau,sigma,mul_add]
  change |Z.avg (fun z => f (r*z)) - Z.avg f| ≤ _ at t
  simp only [e] at t
  exact t

theorem scaled_opSq (hk : Kernel K) (hom : Homogeneous K) (ha : Bounded a 2)
    (hr : r ≠ 0) (th : Scale H ε r) (tz : Scale Z ε r) (x : k) :
    |opSq H Z K (tau x (sigma r a)) - opSq H Z K (tau (r*x) a)| ≤ 12*ε := by
  let f := fun h => op Z K (tau (r*x) a) h ^ 2
  have bound : Bounded f 4 := by
    intro h
    unfold f
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _)
      (op_bound Z hk (a := tau (r*x) a) (fun i => ha _) h) 2).trans_eq (by norm_num)
  have t := Change.bound th (by norm_num : (0:ℝ) < 4) bound
  have p : |opSq H Z K (tau x (sigma r a)) - H.avg (fun h => f (r*h))| ≤ 4*(2*ε) := by
    refine avg_diff H fun h _ => diff_square ?_ ?_ (scaled_op hk hom ha hr tz x h)
    · exact op_bound Z hk (fun i => ha (r*(i+x))) h
    exact op_bound Z hk (fun i => ha (i+r*x)) (r*h)
  exact (abs_sub_le _ _ _).trans ((add_le_add p t).trans_eq (by ring))

theorem dSq_scale (hk : Kernel K) (hom : Homogeneous K) (ha : Bounded a 2)
    (hr : r ≠ 0) (tx : Scale X ε r) (th : Scale H ε r) (tz : Scale Z ε r) :
    |dSq X H Z K (sigma r a) - dSq X H Z K a| ≤ 16*ε := by
  let f := fun x => opSq H Z K (tau x a)
  have t := Change.bound (a := f) tx (by norm_num : (0:ℝ) < 4)
    (fun x => opSq_bound H Z hk (fun i => ha (i+x)))
  have p : |dSq X H Z K (sigma r a) - X.avg (fun x => f (r*x))| ≤ 12*ε :=
    avg_diff X (fun x _ => scaled_opSq hk hom ha hr th tz x)
  exact (abs_sub_le _ _ _).trans ((add_le_add p t).trans_eq (by ring))

#print axioms dSq_trans
#print axioms dSq_scale
end ConcreteF.RayMatrix
