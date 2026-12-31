import Table

/-! Closed finite rows for all requested translates of the original core. -/
open scoped Classical BigOperators
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.Table

variable {k : Type*} [Field k] (T : Table k)

abbrev Rows (U : Finset (Posn k)) := ↥U × Fin T.n
def W (U : Finset (Posn k)) (s : T.Rows U) := T.vol (s.1.val,s.2)
def χ (U : Finset (Posn k)) (s : T.Rows U) := T.read (s.1.val,s.2)
theorem W_nn (U : Finset (Posn k)) (s : T.Rows U) : 0 ≤ T.W U s :=
  div_nonneg (T.nn _) (Nat.cast_nonneg _)

def expand (w : k) (d : ℕ) := (pool w d).image₂ (· * ·) T.core

variable {w : k} {d : ℕ} {g : Posn k}

def inject (hg : small w d g) : T.Active ↪ T.Rows (T.expand w d) where
  toFun s := (⟨g*s.1.val,Finset.mem_image₂.mpr
    ⟨g,mem_pool.mpr hg,_,s.1.property,rfl⟩⟩,s.2)
  inj' i j h := by
    obtain ⟨a,b⟩ := Prod.mk.inj h
    exact Prod.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val a))) b

theorem inject_wt (hg : small w d g) (i : T.Active) :
    T.W (T.expand w d) (T.inject hg i) = T.wt i := rfl

theorem inject_color (hg : small w d g) (i : T.Active) (z : RatFunc k) :
    T.χ (T.expand w d) (T.inject hg i) z = T.colors i (g⁻¹ z) :=
  T.read_act g (i.1.val,i.2) z

theorem expanded_mass (U : Finset (Posn k)) (P : (RatFunc k → Fin 4) → Prop) :
    mass (T.W U) (fun i => P (T.χ U i)) =
      (∑ g ∈ U, mass T.weights (fun i => P (T.read (g,i)))) / T.core.card := by
  unfold mass
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [← Finset.sum_attach U]
  simp only [Finset.sum_div,W,χ,vol,div_mul_eq_mul_div, Finset.attach_eq_univ]

theorem expanded_le (U : Finset (Posn k)) (P : (RatFunc k → Fin 4) → Prop)
    {b : ℝ} (b0 : 0 ≤ b) (size : U.card ≤ 2*T.core.card)
    (one : ∀ g ∈ U, mass T.weights (fun i => P (T.read (g,i))) ≤ b) :
    mass (T.W U) (fun i => P (T.χ U i)) ≤ 2*b := by
  have n : (0:ℝ) < T.core.card := by exact_mod_cast Finset.card_pos.mpr T.nonempty
  rw [expanded_mass,div_le_iff₀ n]
  apply (Finset.sum_le_sum one).trans
  rw [Finset.sum_const,nsmul_eq_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) b0

variable {J : Type*} [Fintype J]

theorem expanded_line (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (f : J → RatFunc k) {z o u : RatFunc k}
    (hf : ∀ j, f j ∈ opSet w d) (hz : z ∈ opSet w d) (hl : ∀ j, runs o u (f j))
    (sec : ∀ j, isSection (f j)) (zs : isSection z) :
    mass (T.W (T.expand w d)) (fun i => allActive (fun j : Option J =>
      T.χ (T.expand w d) i (j.elim z f))) ≤ 2 * (Fintype.card J : ℝ) :=
  T.expanded_le _ (fun c => allActive (fun j : Option J => c (j.elim z f)))
    (Nat.cast_nonneg _) size (fun g hg => (h g hg).line T.nn f hf hz hl sec zs)

theorem expanded_seen (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (s : Finset (RatFunc k)) (hs : s ⊆ opSet w d) :
    mass (T.W (T.expand w d)) (fun i => seen s (T.χ (T.expand w d) i)) ≤ 2 * H s :=
  T.expanded_le _ (seen s) (Nat.cast_nonneg _) size (fun g hg => (h g hg s hs).le)

#print axioms expanded_line
#print axioms expanded_seen
#print axioms inject_color
end ConcreteF.Table
