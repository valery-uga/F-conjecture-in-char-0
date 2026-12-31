import RayMatrixMoves

/-!
# Simultaneous variance on the two sides

At each stage an average over T is compared to the next average over
X. Translation tests bound the quadratic and cross terms separately.
Both sides use the same stage.
-/

open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {k : Type*} [Field k] {T X H Z : Law k} {f : k → ℝ}
    {δ η : ℝ} {M D L m : ℕ}

def mean (T : Law k) (f : k → ℝ) (w : k) := T.avg (fun s => f (w+s))
def moment (B : Law k) (p : k → ℝ) := B.avg (fun w => p w ^ 2)
def variance (B X : Law k) (p q : k → ℝ) :=
  X.avg (fun x => B.avg (fun w => (p (w+x)-q w)^2))

theorem mean_unit (T : Law k) (hf : UnitBound f) : UnitBound (mean T f) :=
  fun _ => T.avg_abs_le (fun _ _ => hf _)

omit [Field k] in
theorem unit_square (hf : UnitBound f) : UnitBound (fun w => f w^2) := by
  intro w
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hf w)

theorem moment_le (B : Law k) (hf : UnitBound f) : moment B f ≤ 1 :=
  B.avg_le (fun w _ => (abs_le.mp (unit_square hf w)).2)

theorem variance_nn (B X : Law k) (p q : k → ℝ) : 0 ≤ variance B X p q :=
  X.avg_nonneg fun _ _ => B.avg_nonneg fun _ _ => sq_nonneg _

theorem mean_near (stage : Stage T X H Z δ M) (hf : UnitBound f) (w : k) :
    |X.avg (fun x => mean T f (w+x)) - mean X f w| ≤ δ^2 := by
  unfold mean
  rw [X.swap,← T.avg_const (X.avg (fun s => f (w+s)))]
  apply avg_diff T
  intro s hs
  have a := stage.xt s hs (fun z => f (w+z)) (fun _ => hf _)
  simp only [add_assoc]
  exact a

theorem variance_upper (B X : Law k) {p q : k → ℝ}
    (hp : UnitBound p) (hq : UnitBound q)
    (tr : ∀ x ∈ X.support, Trans B (δ^2) x)
    (flat : ∀ w, |X.avg (fun x => p (w+x)) - q w| ≤ δ^2) :
    variance B X p q ≤ moment B p - moment B q + 3*δ^2 := by
  have sq1 : X.avg (fun x => B.avg (fun w => (p (w+x))^2)) ≤ moment B p + δ^2 := by
    apply X.avg_le
    intro x hx
    have t := (abs_le.mp (tr x hx _ (unit_square hp))).2
    exact (sub_le_iff_le_add'.mp t)
  have shift : B.avg (fun w => X.avg (fun x => (p (w+x))^2)) ≤ moment B p + δ^2 := by
    rw [B.swap]
    exact sq1
  have single (w : k) : X.avg (fun x => (p (w+x)-q w)^2) ≤
      X.avg (fun x => (p (w+x))^2) - (q w)^2 + 2*δ^2 := by
    have abs : |q w * (X.avg (fun x => p (w+x)) - q w)| ≤ δ^2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hq w)).trans (flat w)
    simp only [sub_sq,X.avg_add,X.avg_sub,X.avg_mul,X.mul_avg,X.avg_const]
    linarith only [(abs_le.mp abs).1]
  have h := B.avg_mono (fun w _ => single w)
  rw [B.avg_add,B.avg_sub,B.avg_const] at h
  rw [variance,X.swap]
  unfold moment at *
  linarith only [h,shift]

theorem stage_variance (stage : Stage T X H Z δ M) (hf : UnitBound f) :
    variance H X (mean T f) (mean X f) + variance Z X (mean T f) (mean X f) ≤
      (moment H (mean T f) + moment Z (mean T f)) -
      (moment H (mean X f) + moment Z (mean X f)) + 6*δ^2 := by
  have h := variance_upper H X (mean_unit T hf) (mean_unit X hf) stage.hx (mean_near stage hf)
  have z := variance_upper Z X (mean_unit T hf) (mean_unit X hf) stage.zx (mean_near stage hf)
  linarith only [h,z]

theorem choose_stage {R : Law k} {U : ℕ → Law k} (size : Sizes η δ D M L m)
    (tests : Tests U H Z R δ M L) (hf : UnitBound f) :
    ∃ j < L, variance H (U (j+1)) (mean (U j) f) (mean (U (j+1)) f) +
      variance Z (U (j+1)) (mean (U j) f) (mean (U (j+1)) f) ≤ 8*δ^2 := by
  let W := fun j => moment H (mean (U j) f) + moment Z (mean (U j) f)
  have nonneg (j) : 0 ≤ W j := add_nonneg
    (H.avg_nonneg fun _ _ => sq_nonneg _) (Z.avg_nonneg fun _ _ => sq_nonneg _)
  have start : W 0 ≤ 2 := (add_le_add (moment_le H (mean_unit (U 0) hf))
    (moment_le Z (mean_unit (U 0) hf))).trans_eq (by norm_num)
  by_contra! fail
  have drop (j) (hj : j < L) : 2*δ^2 < W j - W (j+1) := by
    unfold W
    linarith only [fail j hj,stage_variance (tests.stage j hj) hf]
  have pos : 0 < L := by
    by_contra! h
    have l := size.length
    rw [show L = 0 by omega,Nat.cast_zero,zero_mul] at l
    linarith
  have z := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr pos.ne')
    (fun j hd => drop j (Finset.mem_range.mp hd))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_range_sub'] at z
  linarith only [z,size.length,nonneg L,start]

#print axioms choose_stage
end ConcreteF.RayMatrix
