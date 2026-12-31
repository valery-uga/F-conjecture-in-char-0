import FluctuationReady

/-!
# Six positive profiles in the finite comparison of colors

These lemmas apply with a disjoint union of finitely many charts as base.
Each chart can have its own row multipliers, scale and offset list. The
hypotheses are the three individual empirical estimates and the quartet
rule on the exact requested marks.
-/
open scoped BigOperators Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.FourShifts
open Function Finset
noncomputable section
namespace ConcreteF.Fluct

variable {B I J K : Type*} [Field K] [Fintype B] [Fintype I] [Fintype J]

/-- The six frequencies in Note P. The indices are in order B, C and D. -/
def six (p q r : Fin 4 → B → ℝ) (a : ℝ) (b : B) : Prop :=
  a ≤ p 0 b ∧ a ≤ p 1 b ∧ a ≤ q 0 b ∧ a ≤ q 2 b ∧ a ≤ r 0 b ∧ a ≤ r 3 b

omit [Fintype B] in
theorem product_lower {p q r : Fin 4 → B → ℝ} {a : ℝ} (ha : 0 ≤ a) {b : B}
    (h : six p q r a b) (l : Fin 4) :
    a^3 ≤ p (pattern l).1 b * q (pattern l).2.1 b * r (pattern l).2.2 b := by
  obtain ⟨x₀,x₁,y₀,y₂,z₀,z₃⟩ := h
  have x : a ≤ p (pattern l).1 b := by simp only [pattern]; split <;> assumption
  have y : a ≤ q (pattern l).2.1 b := by simp only [pattern]; split <;> assumption
  have z : a ≤ r (pattern l).2.2 b := by simp only [pattern]; split <;> assumption
  rw [pow_succ,sq]
  exact mul_le_mul (mul_le_mul x y ha (ha.trans x)) z ha
    (mul_nonneg (ha.trans x) (ha.trans y))

theorem six_cost {a m N ε : ℝ} (ha : 0 < a) (hm : 1 ≤ m)
    (hm' : 100 ≤ m*a^7) (hN : 80*m^3 ≤ N)
    (he : 0 ≤ ε) (he' : ε ≤ 1/(100*m^3)) :
    let b := 3*N⁻¹ + 3*ε
    4 * ((3*m + 3*m*b + m^5*b^2)/(m*a^3)^2) < a := by
  have pm : 0 < m := by linarith
  have pn : 0 < N := by exact lt_of_lt_of_le (by positivity) hN
  let b := 3*N⁻¹+3*ε
  have hb : 0 ≤ b := by unfold b; positivity
  have h : b ≤ 1/(10*m^3) := by
    have h₁ := one_div_le_one_div_of_le (by positivity) hN
    unfold b
    rw [← one_div]
    have e : 3*(1/(80*m^3)) + 3*(1/(100*m^3)) ≤ 1/(10*m^3) := by
      field_simp
      norm_num
    linarith only [he',h₁,e]
  have h1 : 3*m*b ≤ 3/10*m := by
    have ht := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10)
      (show 10 ≤ 10*m^3 by linarith [one_le_pow₀ hm (n := 3)]) )
    exact (mul_le_mul_of_nonneg_left (h.trans ht) (by positivity : 0 ≤ 3*m)).trans_eq (by ring)
  have h2 : m^5*b^2 ≤ m/100 := by
    calc
      _ ≤ m^5 * (1/(10*m^3))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h 2) (by positivity)
      _ = 1/(100*m) := by field_simp; norm_num
      _ ≤ m/100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  change 4*((3*m+3*m*b+m^5*b^2)/(m*a^3)^2) < a
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  have gain := mul_le_mul_of_nonneg_left hm' pm.le
  linarith only [gain,h1,h2,pm]

theorem six_profiles
    (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (sub : ∑ b, μ b ≤ 1)
    {N : ℕ} (hN : 0 < N) (t : J → ℝ) (ht : IsLaw t)
    (u : B → J → K) (r : B → I → K)
    (hr : ∀ b i, r b i ≠ 0) (ir : ∀ b, Injective (r b)) (hm : 4 ≤ Fintype.card I)
    (z : B → Quartet K) (χ : B → RatFunc K → Fin 4)
    (T : B → Finset (RatFunc K))
    (quartet : ∀ b, 0 < μ b → QuartetsOn (T b) (χ b))
    (nonzero : ∀ b, 0 < μ b → ∀ s : Draw I J N,
      ((z b).perturb (delta r u b s)).m ≠ 0)
    (covered : ∀ b, 0 < μ b → ∀ s : Draw I J N,
      ((z b).perturb (delta r u b s)).covered (T b) (r b))
    (P Q U : Fin 4 → B → ℝ) {a ε : ℝ}
    (ha : 0 < a) (hm' : 100 ≤ (Fintype.card I:ℝ)*a^7)
    (hn : 80*(Fintype.card I:ℝ)^3 ≤ (N:ℝ))
    (he : 0 ≤ ε) (he' : ε ≤ 1/(100*(Fintype.card I:ℝ)^3))
    (hx : column μ N r u t (matrixRead z r χ Prod.fst) (fun _ => P) Prod.fst ε)
    (hy : column μ N r u t (matrixRead z r χ (fun v => v.2.1))
      (fun _ => Q) (fun v => v.2.1) ε)
    (hz : column μ N r u t (matrixRead z r χ (fun v => v.2.2))
      (fun _ => U) (fun v => v.2.2) ε) :
    mass μ (six P Q U a) < a := by
  have rd := sampled_ready μ hμ sub hN t ht u r hr ir he hx hy hz
  have miss := matrix_missing μ (six P Q U a) z r χ u hr T (fun b hb _ => quartet b hb)
    (fun b hb _ => nonzero b hb) (fun b hb _ => covered b hb)
  have bound := six_estimate _ μ (tri_law hN) hμ sub (by positivity) hm rd _
    miss ha (fun p _ _ hb => product_lower ha.le hb p)
  exact bound.trans_lt (six_cost ha (by exact_mod_cast (show 1 ≤ Fintype.card I by omega))
    hm' hn he he')

section
variable (x y z : RatFunc K) (σ : K)

/-- The factor σ is absorbed in the coordinate direction. -/
def anchorMatrix : Quartet K :=
  ⟨y + RatFunc.C 2*(z-y), RatFunc.C σ*(z-y), -2/σ,-1/σ,x-y+(z-y)⟩

theorem anchor_row (hs : σ ≠ 0) :
    (anchorMatrix x y z σ).row 1 = (y,z,x) := by
  have hh : RatFunc.C σ ≠ 0 := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr hs
  ext <;> simp only [anchorMatrix,Quartet.row,first,second,third,map_one,one_pow,one_mul,
    div_one,map_neg,map_div₀,map_ofNat] <;> field_simp <;> ring

theorem anchor_nonzero (h : ∀ c : K, x-y ≠ RatFunc.C c * (z-y))
    (d : Quad K) : ((anchorMatrix x y z σ).perturb d).m ≠ 0 := by
  intro h0
  apply h (-(1+d.2.2.2*σ))
  simp only [anchorMatrix, Quartet.perturb] at h0
  rw [map_neg,map_add,map_mul,map_one]
  linear_combination h0

end
#print axioms six_profiles
#print axioms anchor_row
#print axioms anchor_nonzero
end ConcreteF.Fluct
