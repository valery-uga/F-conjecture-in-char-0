import FluctuationScarce

/-!
# Two horizontal pairs of quartets and their coloring consequence

Use the ordinary names 1,2,3 for the active colors. In the first chart
the target is t. In the starred chart the active colors have been
renamed so that the target point, now t representing the old 1, again
has the name 1.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Fluct

section
variable {K : Type*} [Field K]

def hor (t : RatFunc K) (s : K) := t + RatFunc.C s*t*(t-1)
def left (t : RatFunc K) (s : K) := -RatFunc.C s*t
def right (t : RatFunc K) (s : K) := 1-RatFunc.C s*(1-t)
def nearT (t : RatFunc K) (s : K) := t+RatFunc.C s*(t-1)
def starX (t : RatFunc K) (s : K) := (1+RatFunc.C s)*t^2-RatFunc.C s*t
def starO (t : RatFunc K) (s : K) := RatFunc.C s*t

theorem hor_ratio_left (t : RatFunc K) (s : K) (hs : 1+s ≠ 0) :
    (hor t s-left t s)*(t-1) =
      RatFunc.C ((1+s)⁻¹)*(hor t s-1)*(t-left t s) := by
  have h : 1 + RatFunc.C s ≠ 0 := by
    rw [← map_one RatFunc.C,← map_add]
    exact (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr hs
  rw [map_inv₀,map_add,map_one]
  unfold hor left
  field_simp
  ring

theorem hor_ratio_right (t : RatFunc K) (s : K) (hs : 1-s ≠ 0) :
    (hor t s-right t s)*(t-0) =
      RatFunc.C ((1-s)⁻¹)*(hor t s-0)*(t-right t s) := by
  have h : 1 - RatFunc.C s ≠ 0 := by
    rw [← map_one RatFunc.C,← map_sub]
    exact (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr hs
  rw [map_inv₀,map_sub,map_one]
  unfold hor right
  field_simp
  ring

theorem star_ratio_left (t : RatFunc K) (s : K) (hs : s ≠ 0) :
    (nearT t s-starO t s)*(t^2-t) =
      RatFunc.C (s⁻¹)*(nearT t s-t)*(t^2-starO t s) := by
  have h := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr hs
  rw [map_inv₀]
  unfold nearT starO
  field_simp
  ring

theorem star_ratio_right (t : RatFunc K) (s : K) (hs : s ≠ 0) :
    (nearT t s-0)*(starX t s-t) =
      RatFunc.C ((1+s)/s)*(nearT t s-t)*(starX t s-0) := by
  have h := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr hs
  rw [map_div₀,map_add,map_one]
  unfold nearT starX
  field_simp
  ring

variable {T : Finset (RatFunc K)} {χ : RatFunc K → Fin 4}

private theorem active {i j z p : RatFunc K} {r : K} (rule : QuartetsOn T χ)
    (hi : i ∈ T) (hj : j ∈ T) (hz : z ∈ T) (hp : p ∈ T)
    (e : (p-i)*(z-j) = RatFunc.C r*(p-j)*(z-i))
    {a b c : Fin 4} (x : χ i = a) (y : χ j = b) (w : χ z = c)
    (h : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) : χ p ≠ 0 := by
  have d := rule _ hi _ hj _ hz _ hp _ e (by rw [x,y]; exact h.1)
    (by rw [x,w]; exact h.2.1) (by rw [y,w]; exact h.2.2.1)
  rw [x,y,w] at d
  rcases d with ha|hb|hc
  · rw [ha]; exact h.2.2.2.1
  · rw [hb]; exact h.2.2.2.2.1
  rw [hc]; exact h.2.2.2.2.2

theorem horizontal_active (rule : QuartetsOn T χ)
    {t : RatFunc K} {s : K} (h₁ : 1+s ≠ 0) (h₂ : 1-s ≠ 0)
    (i : 0 ∈ T) (j : 1 ∈ T) (k : t ∈ T)
    (a : left t s ∈ T) (b : right t s ∈ T) (c : hor t s ∈ T)
    (x : χ t = 1) (y : χ 0 = 2) (z : χ 1 = 3)
    (e : χ (left t s) = 2 ∨ χ (right t s) = 3) : χ (hor t s) ≠ 0 := by
  rcases e with e|e
  · exact active rule a j k c (hor_ratio_left _ _ h₁) e z x (by decide)
  exact active rule b i k c (hor_ratio_right _ _ h₂) e y x (by decide)

theorem starred_active (rule : QuartetsOn T χ)
    {t : RatFunc K} {s : K} (hs : s ≠ 0)
    (i : 0 ∈ T) (j : t ∈ T) (k : t^2 ∈ T)
    (a : starO t s ∈ T) (b : starX t s ∈ T) (c : nearT t s ∈ T)
    (x : χ t = 1) (y : χ 0 = 2) (z : χ (t^2) = 3)
    (e : χ (starO t s) = 2 ∨ χ (starX t s) = 3) : χ (nearT t s) ≠ 0 := by
  rcases e with e|e
  · exact active rule a j k c (star_ratio_left _ _ hs) e x z (by decide)
  exact active rule i j b c (star_ratio_right _ _ hs) y x e (by decide)
end

variable {B : Type*} [Fintype B] (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (sub : ∑ b, μ b ≤ 1)
  {P Q U : Freqs B} {X Y Z : B → Fin 4} {a : ℝ}

include hμ sub in
theorem wrong_observation (ha : 0 < a)
    (clean : mass μ (fun b => actual X Y Z b ∧ ¬ClearColors a P Q U b) ≤ 11*a)
    {x : B → Fin 4} (c₂ : Compare μ (P 2) (fun b => x b = 2) a)
    (c₃ : Compare μ (P 3) (fun b => x b = 3) a) :
    mass μ (fun b => actual X Y Z b ∧ (¬ClearColors a P Q U b ∨ x b = 2 ∨ x b = 3)) ≤
      17*a := by
  refine le_trans (cover_three μ hμ ?_ clean (low_occurrence _ hμ sub ha ha.le c₂)
    (low_occurrence _ hμ sub ha ha.le c₃)) (by linarith)
  rintro b _ ⟨act,m⟩
  by_cases h : ClearColors a P Q U b
  · rcases m with n|e|e
    · exact False.elim (n h)
    · exact Or.inr (Or.inl ⟨e,h.1.1.le⟩)
    exact Or.inr (Or.inr ⟨e,h.1.2.le⟩)
  exact Or.inl ⟨act,h⟩

include hμ sub in
theorem horizontal_test (ha : 0 < a)
    (clean : mass μ (fun b => actual X Y Z b ∧ ¬ClearColors a P Q U b) ≤ 11*a)
    {x y z : B → Fin 4}
    (cx : ∀ i, Compare μ (P i) (fun b => x b = i) a)
    (cy : Compare μ (Q 2) (fun b => y b = 2) a)
    (cz : Compare μ (U 3) (fun b => z b = 3) a)
    (hit : ∀ b, 0 < μ b → actual X Y Z b → y b = 2 ∨ z b = 3 → x b ≠ 0) :
    mass μ (fun b => actual X Y Z b ∧ x b ≠ 1) ≤ 32*a := by
  have bad := wrong_observation μ hμ sub ha clean (cx 2) (cx 3)
  have h₁ := high_failure μ hμ sub ha (by positivity : 0 ≤ 3*a) (cx 1)
  have h₂ := high_failure μ hμ sub ha (by positivity : 0 ≤ 3*a) cy
  have h₃ := high_failure μ hμ sub ha (by positivity : 0 ≤ 3*a) cz
  refine le_trans (cover_two μ hμ ?_ bad ((mass_union_le hμ _ _).trans
    (add_le_add h₁ ((mass_union_le hμ _ _).trans (add_le_add h₂ h₃))))) (by linarith)
  rintro b hb ⟨act,n⟩
  by_cases h : ClearColors a P Q U b
  · by_cases u : x b = 2 ∨ x b = 3
    · exact Or.inl ⟨act,Or.inr u⟩
    have z0 : x b = 0 := by omega
    have m : ¬(y b = 2 ∨ z b = 3) := fun t => hit b hb act t z0
    apply Or.inr
    rcases h.2.2.2 with t|t|t
    · exact Or.inl ⟨n,t.le⟩
    · exact Or.inr (Or.inl ⟨fun h => m (Or.inl h),t.le⟩)
    exact Or.inr (Or.inr ⟨fun h => m (Or.inr h),t.le⟩)
  exact Or.inl ⟨act,Or.inl h⟩

#print axioms horizontal_active
#print axioms starred_active
#print axioms horizontal_test
end ConcreteF.Fluct
