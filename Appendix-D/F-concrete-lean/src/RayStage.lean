import RayCountEnergy
import WordPlateau

/-!
# A common scalar level for the two indicated colors

Integrate the one-step energy drop over the fixed event E₀₁.
Telescoping takes place before choosing a direction or any law B
supported on the list for the selected level.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.RayLaw ConcreteF.RayInitial
open ConcreteF.RayMatrix (UnitBound)
noncomputable section
namespace ConcreteF.RayStage
set_option maxHeartbeats 850000
variable {k J : Type*} [Field k] [Fintype J]
  {μ : J → ℝ} {f g : J → k → ℝ} {E : J → Prop} {H R Q B : Law k}
  {ω δ : ℝ} {n : ℕ}

def power (H R : Law k) (f : k → ℝ) := H.avg (fun h => (profile R f h)^2)

def cost (μ : J → ℝ) (E : J → Prop) (H R : Law k) (f : J → k → ℝ) :=
  wgt μ (fun j => flag (E j) * power H R (f j))

def Dissipates (H R Q : Law k) (W : Finset k) (ω : ℝ) :=
  ∀ w ∈ W, ∀ f : k → ℝ, UnitBound f →
    H.avg (fun h => (profile R f (h*w) - profile Q f h)^2) ≤
      power H R f - power H Q f + 10*ω

theorem cost_nn (nn : ∀ j, 0 ≤ μ j) (E : J → Prop) (H R : Law k) (f : J → k → ℝ) :
    0 ≤ cost μ E H R f :=
  wgt_nn nn (fun _ => mul_nonneg (flag_nn _) (H.avg_nonneg fun _ _ => sq_nonneg _))

theorem cost_le (nn : ∀ j, 0 ≤ μ j) (em : mass μ E ≤ 2)
    (H R : Law k) (hf : ∀ j, UnitBound (f j)) : cost μ E H R f ≤ 2 := by
  refine le_trans (wgt_mono nn (g := fun j => flag (E j)) ?_) em
  intro j
  apply mul_le_of_le_one_right (flag_nn _)
  refine H.avg_le fun h _ => ?_
  rw [←sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (R.avg_abs_le fun _ _ => hf _ _)

variable {W : Finset k}

theorem noise_le (step : Dissipates H R Q W ω) {F : k → ℝ}
    (u : UnitBound F) (sub : B.support ⊆ W) :
    H.avg (noise R Q B F) ≤ power H R F - power H Q F + 10*ω := by
  unfold noise
  rw [H.swap B (fun h w => (profile R F (h*w)-profile Q F h)^2)]
  exact B.avg_le (fun w hw => step w (sub hw) _ u)

theorem integrated (nn : ∀ j, 0 ≤ μ j) (em : mass μ E ≤ 2)
    (no : 0 ≤ ω) (step : Dissipates H R Q W ω)
    (hf : ∀ j, UnitBound (f j)) (sub : B.support ⊆ W) :
    wgt (RayCount.joint μ H.p)
      (fun j => flag (E j.1) * noise R Q B (f j.1) j.2.val) ≤
        cost μ E H R f - cost μ E H Q f + 20*ω := by
  rw [joint_wgt μ H E (fun j => noise R Q B (f j))]
  refine (wgt_mono nn (g := fun j => flag (E j) *
    (power H R (f j) - power H Q (f j) + 10*ω))
    (fun j => mul_le_mul_of_nonneg_left (noise_le step (hf j) sub) (flag_nn _))).trans ?_
  have m := mul_le_mul_of_nonneg_right em (by positivity : 0 ≤ 10*ω)
  unfold cost wgt
  unfold mass at m
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [←mul_assoc,←Finset.sum_mul] at m ⊢
  linarith only [m]

theorem balance (nn : ∀ j, 0 ≤ μ j) (em : mass μ E ≤ 2)
    (no : 0 ≤ ω) (step : Dissipates H R Q W ω)
    (hf : ∀ j, UnitBound (f j)) (sub : B.support ⊆ W) :
    0 ≤ cost μ E H R f - cost μ E H Q f + 20*ω := by
  apply le_trans _ (integrated nn em no step hf sub)
  exact wgt_nn (RayCount.joint_nn μ H.p nn H.law.nn)
    (fun j => mul_nonneg (flag_nn _) (B.avg_nonneg fun _ _ => sq_nonneg _))

theorem select (nn : ∀ j, 0 ≤ μ j) (em : mass μ E ≤ 2)
    (hf : ∀ j, UnitBound (f j)) (hg : ∀ j, UnitBound (g j))
    (hN : 0 < n) {S : ℕ → Law k} {L : ℕ → Finset k} (no : 0 ≤ ω)
    (steps : ∀ i < n, Dissipates H (S i) (S (i+1)) (L i) ω)
    (budget : 4 * (n:ℝ)⁻¹ + 40*ω ≤ 5*δ^8) :
    ∃ i < n, ∀ B : Law k, B.support ⊆ L i →
      Control μ H (S i) (S (i+1)) B E f δ ∧ Control μ H (S i) (S (i+1)) B E g δ := by
  let F := fun i => cost μ E H (S i) f
  let G := fun i => cost μ E H (S i) g
  let s := fun i => (F i+G i)/4
  have bound : s 0 ≤ 1 := by
    unfold s F G
    linarith only [cost_le nn em H (S 0) hf,cost_le nn em H (S 0) hg]
  have pos (i) : 0 ≤ s i :=
    div_nonneg (add_nonneg (cost_nn nn _ _ _ _) (cost_nn nn _ _ _ _)) (by norm_num)
  obtain ⟨i,hi,drop⟩ := WordEst.flat_step hN s pos bound
  refine ⟨i,hi,fun B inc => ?_⟩
  unfold s F G at drop
  constructor
  · exact (integrated nn em no (steps i hi) hf inc).trans (by
      linarith only [balance nn em no (steps i hi) hg inc,drop,budget])
  exact (integrated nn em no (steps i hi) hg inc).trans (by
    linarith only [balance nn em no (steps i hi) hf inc,drop,budget])

theorem charges (hd : 0 < δ) (small : δ ≤ 1/8) (q : (n:ℝ)⁻¹ ≤ δ^8) :
    4*(n:ℝ)⁻¹ + 40*δ^12 ≤ 5*δ^8 := by
  have e : 40*δ^4 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le small 4) (by norm_num : (0:ℝ) ≤ 40)).trans
      (by norm_num)
  have z := mul_le_mul_of_nonneg_right e (by positivity : (0:ℝ) ≤ δ^8)
  linarith only [q,z]

#print axioms integrated
#print axioms select
#print axioms charges
end ConcreteF.RayStage
