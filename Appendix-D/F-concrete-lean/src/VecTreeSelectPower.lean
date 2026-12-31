import VecTreeAmplitude
import VecBasicJoint

/-!
# A common amplitude stage controlling all needed exponents

The stage is selected by the sum of squared norms over both side
components and all places. Each component uses one of the independent
power-difference averages in the preceding file. No amplitude depends
on an unobserved function in the statement of the tests.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k G U S : Type*} [Field k] [CommGroup G] [Fintype U] [Fintype S]
    {T : Table k} {L : ℕ → ℕ} {f : T.Point → ℝ}

theorem transfer_power (D : G →* Posn k) (g : U → G)
    (h : ∀ n, 0 < L n) (hf : FiniteVec T f) (size : rootNorm T f ≤ 1)
    {u : ℝ} (hu : 0 < u) (n : ℕ)
    (drop : sqNorm T (applyOp T D (stage g L n) f - applyOp T D (stage g L (n+1)) f) ≤ u^2)
    (a : U) (j : ℕ) (bound : 2*j ≤ u*(L n:ℝ)) :
    let b := applyOp T D (stage g L n) f
    rootNorm T (shift T (D (g a ^ j)) b - b) ≤ 3*u := by
  let y := applyOp T D (stage g L n) f
  let z := applyOp T D (stage g L (n+1)) f
  have hy : FiniteVec T y := apply_finite _ _ _ hf
  have hz : FiniteVec T z := apply_finite _ _ _ hf
  let r := D (g a ^ j)
  have diff : rootNorm T (y-z) ≤ u := Real.sqrt_le_iff.mpr ⟨hu.le,drop⟩
  have step : rootNorm T (shift T r z - z) ≤ u :=
    (stage_power D g h hf size n a j).trans ((div_le_iff₀ (by exact_mod_cast h n)).mpr bound)
  have tr := rootNorm_triangle T (hy.shift r) (hz.shift r) hy
  rw [rootNorm_shift_sub] at tr
  have tr' := rootNorm_triangle T (hz.shift r) hz hy
  rw [rootNorm_sub_comm T z y] at tr'
  exact tr.trans (by linarith only [tr',step,diff])

theorem transfer_R_power (D : G →* Posn k) (g : U → G)
    (h : ∀ n, 0 < L n) (hf : FiniteVec T f) (size : rootNorm T f ≤ 1)
    {u : ℝ} (hu : 0 < u) (n : ℕ)
    (drop : sqNorm T (applyOp T D (stage g L n) f - applyOp T D (stage g L (n+1)) f) ≤ u^2)
    (a : U) (j : ℕ) (bound : 2*j ≤ u*(L n:ℝ)) :
    let b := applyOp T D (Spectral.R (ampLaw U L n) (ampWord g L n)) f
    rootNorm T (shift T (D (g a ^ j)) b - b) ≤ 3*u := by
  have fin := apply_finite T D (stage g L n) hf
  dsimp only
  rw [Spectral.R,apply_mul,← apply_shift,← map_sub]
  exact (rootNorm_P T D (ampLaw_law U h n) _ ((fin.shift _).sub fin)).trans
    (transfer_power D g h hf size hu n drop a j bound)

def stageValue (T : Table k) (D : Fin 2 → G →* Posn k) (b : Vectors T (Fin 2))
    (g : S → U → G) (L : ℕ → ℕ) (j : ℕ) (v : S) (i : Fin 2) :=
  applyOp T (D i) (stage (g v) L (j+1)) (b i)

theorem select_power (D : Fin 2 → G →* Posn k) (g : S → U → G)
    (h : ∀ n, 0 < L n) {b : Vectors T (Fin 2)} (hb : ∀ i, FiniteVec T (b i))
    (size : ∀ i, rootNorm T (b i) ≤ 1)
    {u : ℝ} (hu : 0 < u) {J : ℕ} (pos : 0 < J) (steps : 2*(Fintype.card S:ℝ) ≤ J*u^2)
    (degrees : ℕ → ℕ)
    (long : ∀ j < J, 2*(degrees j:ℝ) ≤ u*(L (j+1):ℝ)) :
    ∃ j < J, ∀ v a i, ∀ n : ℕ, n ≤ degrees j →
      let y := applyOp T (D i) (Spectral.R (ampLaw U L (j+1)) (ampWord (g v) L (j+1))) (b i)
      rootNorm T (shift T (D i (g v a ^ n)) y - y) ≤ 3*u := by
  let Y := stageValue T D b g L
  let val (j : ℕ) := ∑ v : S, ∑ i : Fin 2, sqNorm T (Y j v i)
  have start : val 0 ≤ (J:ℝ)*u^2 := by
    have h₁ (v : S) (i : Fin 2) : sqNorm T (Y 0 v i) ≤ 1 := by
      have h0 : rootNorm T (Y 0 v i) ≤ 1 :=
        (stage_bound (D i) (g v) h (hb i) 1).trans (size i)
      simpa only [rootNorm_sq, one_pow] using pow_le_pow_left₀ (rootNorm_nn _ _) h0 2
    refine le_trans (Finset.sum_le_sum fun v _ =>
      Finset.sum_le_sum fun i _ => h₁ v i) (le_trans ?_ steps)
    simp [mul_comm]
  have lo : 0 ≤ val J :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sqNorm_nn _ _
  obtain ⟨j,hj,drop⟩ := decreasing_step val pos lo start
  let diff (v : S) (i : Fin 2) := sqNorm T (Y j v i - Y (j+1) v i)
  have total : (∑ v, ∑ i, diff v i) ≤ u^2 := by
    refine le_trans (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ =>
      stage_residual (D i) (g v) h (hb i) (j+1)) ?_
    simp only [Finset.sum_sub_distrib]
    exact sub_le_iff_le_add'.mpr drop
  have one (v : S) (i : Fin 2) : diff v i ≤ u^2 := by
    have nn (v : S) (i : Fin 2) : 0 ≤ diff v i := sqNorm_nn T _
    have lower := Finset.single_le_sum (f := diff v) (fun a _ => nn v a)
      (Finset.mem_univ i)
    have upper := Finset.single_le_sum (f := fun w => ∑ i, diff w i)
      (fun w _ => Finset.sum_nonneg fun i _ => nn w i) (Finset.mem_univ v)
    exact lower.trans (upper.trans total)
  refine ⟨j,hj,?_⟩
  intro v a i n hn
  have bn : 2*(n:ℝ) ≤ u*(L (j+1):ℝ) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num : (0:ℝ) ≤ 2)).trans (long j hj)
  exact transfer_R_power (D i) (g v) h (hb i) (size i) hu (j+1) (one v i) a n bn

#print axioms transfer_power
#print axioms transfer_R_power
#print axioms select_power
end ConcreteF.TriEnergy.Tree
