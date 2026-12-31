import FluctuationProfile
import FluctuationQuartet

/-!
# Large expected D population on the exceptional row

At a coloring with D total at least T, multiply each row by the
same factor T divided by the D total. This is a number in [0,1].
It makes the rescaled D total exactly T and avoids cutting the sum
at an integral row.
-/
open scoped BigOperators Classical
open ConcreteF.Final ConcreteF.TriEnergy
open Finset Function
noncomputable section
namespace ConcreteF.Fluct

variable {B I K : Type*} [Field K] [Fintype B] [Fintype I]
variable {S : I → Type*} [∀ i, Fintype (S i)]

def zeroProfile (I : Type*) (p : K → Fin 4 → B → ℝ) : Profile I B :=
  fun _ => p 0

def rowProfile (r : I → K) (p : K → Fin 4 → B → ℝ) : Profile I B :=
  fun i => p (r i)

def rowPredict (r : I → K) (p : K → Fin 4 → B → ℝ) :=
  predict (zeroProfile I p) (zeroProfile I p) (rowProfile r p)

def GoodRows (r : I → K) (p : K → Fin 4 → B → ℝ) (a T : ℝ) (b : B) (i₀ : I) :=
  a ≤ p 0 0 b ∧ a ≤ p 0 1 b ∧ a ≤ p 0 2 b ∧ a ≤ p (r i₀) 0 b ∧
    T ≤ ∑ i, p (r i) 3 b

theorem rows_cost (q : ScalarLaws B S) (μ : B → ℝ)
    (hq : ∀ b i, IsLaw (q b i)) (hμ : ∀ b, 0 ≤ μ b) (hsub : ∑ b, μ b ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hm : 4 ≤ Fintype.card I)
    (r : I → K) (p : K → Fin 4 → B → ℝ) (hp : ∀ y c b, p y c b ∈ Set.Icc (0:ℝ) 1)
    {F : Fin 4 → I → Obs B S} (h : Ready q μ ε F (rowPredict r p))
    (G : B → Prop) (i₀ : I) (miss : Absent μ G F)
    {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (good : ∀ b, G b → GoodRows r p a T b i₀) :
    a^3 * mass μ G ≤ ε + 3 * ((3*T + 3*Fintype.card I*ε +
      (Fintype.card I:ℝ)^5*ε^2)/(a^2*T)^2) := by
  let D (b : B) := ∑ i, p (r i) 3 b
  let f (b : B) := if G b then T / D b else 0
  have f_unit (b : B) : f b ∈ Set.Icc 0 1 := by
    by_cases hb : G b
    · have hD : T ≤ D b := (good b hb).2.2.2.2
      have h0 := hT.trans_le hD
      rw [show f b = T / D b from if_pos hb]
      exact ⟨div_nonneg hT.le h0.le,(div_le_one h0).mpr hD⟩
    simp [f,hb]
  have f_total (b : B) (hb : G b) : f b * D b = T := by
    have hD : T ≤ D b := (good b hb).2.2.2.2
    rw [show f b = T / D b from if_pos hb,div_mul_cancel₀ _ (hT.trans_le hD).ne']
  have prod (c : Fin 4) (hc : c ≠ 3) (i : I) (b : B) :
      rowPredict r p c i b = p 0 (pattern c).1 b * p 0 (pattern c).2.1 b * p (r i) 3 b := by
    simp only [rowPredict,predict,zeroProfile,rowProfile,pattern,if_neg hc]
  refine rows_estimate q μ hq hμ hsub he hm h G i₀ miss (fun _ => f)
    (fun _ b => (abs_of_nonneg (f_unit b).1).trans_le (f_unit b).2)
    (mul_pos (pow_pos ha 2) hT) hT.le ?_ ?_ ?_
  · intro c hc b hb
    obtain ⟨t₀,t₁,t₂,_,_⟩ := good b hb
    have hX : a ≤ p 0 (pattern c).1 b := by simp only [pattern]; split <;> assumption
    have hY : a ≤ p 0 (pattern c).2.1 b := by simp only [pattern]; split <;> assumption
    have h₂ : a^2 ≤ p 0 (pattern c).1 b * p 0 (pattern c).2.1 b := by
      rw [sq]; exact mul_le_mul hX hY ha.le (hp _ _ _).1
    simp only [prod c hc,← mul_sum]
    change a^2*T ≤ f b * (p 0 (pattern c).1 b * p 0 (pattern c).2.1 b * D b)
    rw [mul_left_comm, f_total b hb]
    exact mul_le_mul_of_nonneg_right h₂ hT.le
  · intro c hc b
    simp only [prod c hc,← mul_sum]
    by_cases hb : G b
    · have ub := (unit_mul (hp 0 (pattern c).1 b) (hp 0 (pattern c).2.1 b)).2
      have hn : 0 ≤ D b := sum_nonneg fun _ _ => (hp _ _ _).1
      have g : f b^2 ≤ f b := by
        rw [sq]; exact mul_le_of_le_one_right (f_unit b).1 (f_unit b).2
      exact (mul_le_mul g (mul_le_of_le_one_left hn ub)
        (mul_nonneg (mul_nonneg (hp _ _ _).1 (hp _ _ _).1) hn)
        (f_unit b).1).trans_eq (f_total b hb)
    simp [f,hb,hT.le]
  · intro b hb
    obtain ⟨_,h1,h2,h3,_⟩ := good b hb
    change a^3 ≤ p 0 1 b * p 0 2 b * p (r i₀) 0 b
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul h1 h2 ha.le (hp _ _ _).1)
      h3 ha.le (mul_nonneg (hp _ _ _).1 (hp _ _ _).1)

#print axioms rows_cost
end ConcreteF.Fluct
