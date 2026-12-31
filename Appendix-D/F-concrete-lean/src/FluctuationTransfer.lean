import FluctuationMove
import ChartDefs

/-!
# Returning from the normalized plane

The three colors in the second chart control the inactive-color exception
in the original chart. All bounds are on a fixed event where the four
input witnesses exceed the threshold. The index set may be a disjoint
union of finitely many charts.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.SecondChart (sec fourth pole Good)
noncomputable section
namespace ConcreteF.Fluct

section
variable {K : Type*} [Field K] {x y z : K × K}

theorem parent_quartet (h : Good x y z) (u : RatFunc K) :
    (sec x+u - (sec y+u)) * (sec z+u - (fourth x y z+u)) =
      RatFunc.C (1-pole x y z) * (sec x+u - (fourth x y z+u)) *
        (sec z+u - (sec y+u)) := by
  rw [map_sub,map_one]
  linear_combination h.quartet

theorem parent_active {T : Finset (RatFunc K)} {χ : RatFunc K → Fin 4}
    (h : Good x y z) (rule : QuartetsOn T χ) (u : RatFunc K)
    (hx : sec x+u ∈ T) (hy : sec y+u ∈ T) (hz : sec z+u ∈ T) (hp : fourth x y z+u ∈ T)
    (by' : χ (sec y+u) = 2) (bz : χ (sec z+u) = 3) (bp : χ (fourth x y z+u) = 1) :
    χ (sec x+u) ≠ 0 := by
  have ht := rule _ hy _ hp _ hz _ hx _ (parent_quartet h u)
    (by rw [by',bp];decide) (by rw [by',bz];decide) (by rw [bp,bz];decide)
  rw [by',bp,bz] at ht
  omega
end

variable {B J : Type*} [Fintype B] [Fintype J]

/-- Each test concerns the original tricolored triangle, with color 1
assigned to the point to be moved. The hypothesis about the two partners
is exactly the consequence of the two constant quartets. -/
theorem horizontal_bound (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (sub : ∑ b, μ b ≤ 1)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {X Y Z : B → Fin 4} {P Q U : Freqs B}
    (clean : mass μ (fun b => actual X Y Z b ∧ ¬ClearColors a P Q U b) ≤ 11*a)
    {q : J → ℝ} (hq : IsLaw q)
    {x y z : B → J → Fin 4}
    (cx : ∀ j i, Compare μ (P i) (fun b => x b j = i) a)
    (cy : ∀ j, Compare μ (Q 2) (fun b => y b j = 2) a)
    (cz : ∀ j, Compare μ (U 3) (fun b => z b j = 3) a)
    (hit : ∀ b, 0 < μ b → actual X Y Z b → ∀ j, y b j = 2 ∨ z b j = 3 → x b j ≠ 0)
    (emp : wgt μ (fun b => (mass q (fun j => x b j = 1) - P 1 b)^2) ≤ a^2)
    (hp : ∀ b, P 1 b ≤ 1)
    {E : B → Prop} (cmp : Compare μ (P 1) E a) :
    mass μ (fun b => actual X Y Z b ∧ ¬E b) ≤ 36*Real.sqrt a := by
  have test (j : J) := horizontal_test _ hμ sub ha clean (cx j) (cy j) (cz j)
    (fun b hb u => hit b hb u j)
  exact horizontal_displacement μ hμ sub _ ha ha1 hp
    (horizontal_mean μ hμ sub _ hq (fun b j => x b j = 1) ha.le test emp) cmp

/-- Move one of the endpoints in the weighted chart, then forget its
density on the event where the endpoint witness is large. -/
theorem undo_child {ν g : B → ℝ} (hν : ∀ b, 0 ≤ ν b)
    {G H : B → Prop} (inc : ∀ b, G b → H b)
    {τ : ℝ} (ht : 0 < τ) (hg : ∀ b, G b → τ ≤ g b)
    {Y : B → Prop} {a : ℝ}
    (h : mass (weighted ν g) (fun b => H b ∧ ¬Y b) ≤ 36*Real.sqrt a) :
    mass ν (fun b => G b ∧ ¬Y b) ≤ 36*Real.sqrt a/τ^2 :=
  unweight hν ht hg ((mass_mono (weighted_nn hν g)
    (fun b t => ⟨inc b t.1,t.2⟩)).trans h)

/-- One displaced point in the distinguished original row. The three
other points of the common quartet have already been controlled on the
event G by the three child tests. -/
theorem child_comparison {ν f : B → ℝ} (hν : ∀ b, 0 ≤ ν b)
    (hf : ∀ b, f b ∈ Set.Icc (0:ℝ) 1) (sub : ∑ b, weighted ν f b ≤ 1)
    (G : B → Prop) {a τ : ℝ} (ha : 0 < a)
    {X Y Z : B → Fin 4} {P Q U : Freqs B}
    (inc : ∀ b, G b → actual X Y Z b)
    (clean : mass (weighted ν f) (fun b => actual X Y Z b ∧ ¬ClearColors a P Q U b) ≤ 11*a)
    {x : B → Fin 4} {y z p : B → Prop}
    (active : ∀ b, 0 < weighted ν f b → G b → y b → z b → p b → x b ≠ 0)
    (cy : mass ν (fun b => G b ∧ ¬ y b) ≤ 36*Real.sqrt a/τ^2)
    (cz : mass ν (fun b => G b ∧ ¬ z b) ≤ 36*Real.sqrt a/τ^2)
    (cp : mass ν (fun b => G b ∧ ¬ p b) ≤ 36*Real.sqrt a/τ^2)
    (x₂ : Compare (weighted ν f) (P 2) (fun b => x b = 2) a)
    (x₃ : Compare (weighted ν f) (P 3) (fun b => x b = 3) a) :
    mass (weighted ν f) (fun b => G b ∧ x b ≠ 1) ≤ 17*a + 108*Real.sqrt a/τ^2 := by
  let μ := weighted ν f
  have nn := weighted_nn hν f
  have bd := wrong_observation μ nn sub ha clean x₂ x₃
  have child : mass μ (fun b => G b ∧ x b = 0) ≤ 108*Real.sqrt a/τ^2 := by
    refine le_trans (cover_three _ nn ?_ ((weight_down hν hf _).trans cy)
      ((weight_down hν hf _).trans cz) ((weight_down hν hf _).trans cp))
      (by exact le_of_eq (by ring))
    rintro b hb ⟨h,e⟩
    by_cases yy : y b
    · by_cases zz : z b
      · exact Or.inr (Or.inr ⟨h,fun u => active b hb h yy zz u e⟩)
      exact Or.inr (Or.inl ⟨h,zz⟩)
    exact Or.inl ⟨h,yy⟩
  refine cover_two _ nn ?_ bd child
  rintro b _ ⟨h,n⟩
  by_cases h0 : x b = 0
  · exact Or.inr ⟨h,h0⟩
  exact Or.inl ⟨inc b h,Or.inr (by omega)⟩

/-- The final bound (7) for every requested shift, measured on the
original finite table. -/
theorem observation_bound {ν f : B → ℝ} (hν : ∀ b, 0 ≤ ν b)
    (sub : ∑ b, weighted ν f b ≤ 1)
    {a τ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ht : 0 < τ) (ht1 : τ ≤ 1)
    (G : B → Prop) (hf : ∀ b, G b → τ ≤ f b)
    {p : B → ℝ} (hp : ∀ b, p b ≤ 1)
    {q : J → ℝ} (hq : IsLaw q) (X : B → J → Prop)
    (h : ∀ j, mass (weighted ν f) (fun b => G b ∧ ¬X b j) ≤ 17*a + 108*Real.sqrt a/τ^2)
    (emp : wgt (weighted ν f) (fun b => (mass q (X b)-p b)^2) ≤ a^2)
    {E : B → Prop} (cmp : Compare (weighted ν f) p E a) :
    mass ν (fun b => G b ∧ ¬ E b) ≤ 132 * Real.sqrt (Real.sqrt a) / τ^3 := by
  apply parent_displacement hν sub ha ha1 ht ht1 G hf hp _ cmp
  exact (empirical_to_mean _ (weighted_nn hν f) sub G hq X ha.le h emp).trans_eq (by ring)

#print axioms parent_active
#print axioms horizontal_bound
#print axioms child_comparison
#print axioms observation_bound
end ConcreteF.Fluct
