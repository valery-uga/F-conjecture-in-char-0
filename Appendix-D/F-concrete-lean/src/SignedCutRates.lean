import SignedCutApply

/-!
# Parameters for passing to individual places

The new level depends only on the previous threshold and the desired
coverage loss. The comparison tolerance can then be fixed. The two
small tolerances for averaging precede all the finite sets of places
and all the motion lists.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Signed

def clipSize (τ δ : ℝ) : ℝ := ⌈64/(δ*τ^2)⌉₊
def beta (τ δ : ℝ) := τ / (2*clipSize τ δ)
def level (τ δ : ℝ) := beta τ δ / 32
def tolerance (τ δ u η : ℝ) :=
  min (min (1/10) (η/20)) (min (δ*τ^2/(128*(1+clipSize τ δ))) (u*τ*δ/10^5))
def precision (τ δ u η : ℝ) := min (beta τ δ * δ/10) (tolerance τ δ u η ^2/4)
def stages (ε : ℝ) := ⌈4/ε^2⌉₊

variable {τ δ η u ε : ℝ}

theorem clipSize_bounds (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    1 ≤ clipSize τ δ ∧ 64 ≤ clipSize τ δ * δ * τ^2 := by
  have h := (div_le_iff₀ (show 0 < δ*τ^2 by positivity)).mp (Nat.le_ceil (64/(δ*τ^2)))
  have m : 64 ≤ clipSize τ δ * δ * τ^2 := by rw [mul_assoc]; exact h
  have prod := mul_le_one₀ hd1 (sq_nonneg _) (pow_le_one₀ ht.le ht1)
  have le := mul_le_of_le_one_right (show 0 ≤ clipSize τ δ from Nat.cast_nonneg _) prod
  exact ⟨by linarith only [le,m],m⟩

theorem level_bounds (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    0 < level τ δ ∧ level τ δ ≤ 1 := by
  have c := (clipSize_bounds ht ht1 hd hd1).1
  have b : 0 < clipSize τ δ := by linarith
  refine ⟨by unfold level beta; positivity, ?_⟩
  unfold level beta
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 32), div_le_iff₀ (by positivity : 0 < 2*clipSize τ δ)]
  linarith

theorem cut_rates (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hu : 0 < u) (hη : 0 < η) :
    Rates τ (clipSize τ δ) u (tolerance τ δ u η) (precision τ δ u η) δ η ∧
    0 < tolerance τ δ u η ∧ tolerance τ δ u η ≤ 1 ∧
    0 < precision τ δ u η ∧ precision τ δ u η ≤ tolerance τ δ u η ^ 2 / 4 ∧
    precision τ δ u η ≤ 1/10 := by
  obtain ⟨hc,m⟩ := clipSize_bounds ht ht1 hd hd1
  have pc : 0 < clipSize τ δ := by linarith
  have pe : 0 < tolerance τ δ u η := by unfold tolerance; positivity
  have px : 0 < precision τ δ u η := by unfold precision beta; positivity
  have e1 : tolerance τ δ u η ≤ 1/10 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : tolerance τ δ u η ≤ η/20 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : tolerance τ δ u η ≤ δ*τ^2/(128*(1+clipSize τ δ)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have e4 : tolerance τ δ u η ≤ u*τ*δ/10^5 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have x1 : precision τ δ u η ≤ beta τ δ * δ/10 := min_le_left _ _
  have x2 : precision τ δ u η ≤ tolerance τ δ u η ^ 2 / 4 := min_le_right _ _
  have x3 : precision τ δ u η ≤ 1/10 := by
    linarith only [x2, pow_le_pow_left₀ pe.le e1 2]
  refine ⟨⟨ht,hc,hu,hd,hd1,m,?_,pe.le,?_,px.le,?_,?_⟩,pe,by linarith only [e1],px,x2,x3⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp e3
  · linarith only [e4]
  · unfold beta at x1
    linarith only [x1]
  · linarith only [e2]

theorem stages_bound (h : 0 < ε) : 4 ≤ (stages ε : ℝ) * ε^2 :=
  (div_le_iff₀ (by positivity : 0 < ε^2)).mp (Nat.le_ceil _)

#print axioms cut_rates
#print axioms stages_bound
end ConcreteF.TriEnergy.Signed
