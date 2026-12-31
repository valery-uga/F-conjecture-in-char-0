import StarsProfileData

/-!
# Two probes per row and the loss for the named colors

All estimates are finite sums. The comparison for a fixed label permits
a thickened test of its row frequencies. We first derive bounds that are
uniform over all the named witnesses and the two transversal spokes.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Row

variable {H k B J Y : Type*} [Fintype H] [Fintype B] [Fintype J] [Fintype Y]

theorem distance_coord (u v : Pr H) (i : H) (c : Fin 4) :
    |u i c - v i c| ≤ distance u v := by
  have step : |u i c - v i c| ≤ ∑ d, |u i d - v i d| :=
    Finset.single_le_sum (f := fun d => |u i d - v i d|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
  exact step.trans (Finset.single_le_sum
    (f := fun j => ∑ d, |u j d - v j d|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

theorem distance_sum (u v : Pr H) (c : Fin 4) :
    |(∑ i, u i c) - ∑ i, v i c| ≤ distance u v := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact Finset.single_le_sum (f := fun d => |u i d - v i d|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ c)

theorem wgt_cap (μ : B → ℝ) (hw : ∀ b,0 ≤ μ b) (sub : ∑ b,μ b ≤ 1)
    {f : B → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ b, f b ≤ r) : wgt μ f ≤ r := by
  refine (wgt_mono hw (g := fun _ => r) h).trans ?_
  rw [wgt,← Finset.sum_mul]
  exact mul_le_of_le_one_left hr sub

theorem threshold_loss (μ : B → ℝ) (hw : ∀ b,0 ≤ μ b) (sub : ∑ b,μ b ≤ 1)
    (X : H → k → B → Fin 4) (p : H → Fin 4 → B → ℝ)
    {U : Finset k} {a e : ℝ} (pa : 0 < a) (cmp : Comparison μ X p U a e)
    (j : Witness H k) (hu : j.t ∈ U) :
    wgt μ (fun b => flag (p j.r j.c b < 2*a) * flag (X j.r j.t b = j.c)) ≤ 3*a+e := by
  let P := fun u : Pr H => u j.r j.c < 2*a
  let Q := fun u : Pr H => u j.r j.c < 3*a
  have thickened : thick a P Q := by
    intro u v h close
    have lower := (abs_lt.mp ((distance_coord u v j.r j.c).trans_lt close)).1
    unfold P at h; unfold Q
    linarith only [h,lower]
  refine (cmp j.r j.c j.t hu P Q thickened).trans (add_le_add ?_ le_rfl)
  refine wgt_cap μ hw sub (by positivity) (fun b => ?_)
  by_cases h : Q (freq p b)
  · rw [flag_true h,one_mul]
    exact h.le
  rw [flag_false h,zero_mul]
  positivity

/-- Deterministic cost of summing a nonnegative quantity over probes.
Only two copies of any one row can occur. -/
theorem two_per_row (S : Y → Spot H k)
    (fib : ∀ i, (Finset.univ.filter fun y => (S y).r = i).card ≤ 2)
    (g : H → ℝ) (pos : ∀ i, 0 ≤ g i) :
    (∑ y, g (S y).r) ≤ 2 * ∑ i, g i := by
  have eq (y : Y) : g (S y).r = ∑ i, if (S y).r = i then g i else 0 := by simp
  simp_rw [eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fib i) (pos i)

def probeCount (X : H → k → B → Fin 4) (S : Y → Spot H k) (c : Fin 4) (b : B) : ℝ :=
  ∑ y, flag (X (S y).r (S y).t b = c)

theorem probe_bound (μ : B → ℝ) (hw : ∀ b,0 ≤ μ b)
    (X : H → k → B → Fin 4) (p : H → Fin 4 → B → ℝ)
    (hp : ∀ i c b, p i c b ∈ Set.Icc (0:ℝ) 1)
    (S : Y → Spot H k) {U : Finset k} {a e T : ℝ}
    (he : 0 ≤ e) (fib : ∀ i, (Finset.univ.filter fun y => (S y).r = i).card ≤ 2)
    (su : ∀ y, (S y).t ∈ U) (cmp : Comparison μ X p U a e)
    {P Q : Pr H → Prop} (th : thick a P Q) (c : Fin 4)
    (cap : wgt μ (fun b => flag (Q (freq p b)) * ∑ i, p i c b) ≤ T) :
    wgt μ (fun b => flag (P (freq p b)) * probeCount X S c b) ≤
      2*T + 2*(Fintype.card H:ℝ)*e := by
  let g (i : H) := wgt μ (fun b => flag (Q (freq p b)) * p i c b) + e
  have nn (i : H) : 0 ≤ g i :=
    add_nonneg (wgt_nn hw (fun b => mul_nonneg (flag_nn _) (hp i c b).1)) he
  have hi (y : Y) : wgt μ (fun b => flag (P (freq p b)) *
      flag (X (S y).r (S y).t b = c)) ≤ g (S y).r :=
    cmp _ _ _ (su y) _ _ th
  simp only [probeCount, Finset.mul_sum, wgt_sum] at cap ⊢
  refine (Finset.sum_le_sum (fun y _ => hi y)).trans ((two_per_row S fib g nn).trans ?_)
  simp only [g, Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith only [cap]

#print axioms probe_bound
end ConcreteF.Row
