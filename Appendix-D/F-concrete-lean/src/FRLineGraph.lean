import FRLineRotate

/-!
# From scarce colors on fixed lines to a line sampled through two points

Use an affine graph in each coordinate direction. With the unit-difference
test on the first coordinates, the two second coordinates uniquely
determine the intercept and slope. The second graph handles the other
coordinate. The graphs may overlap, which accounts for the factor two.
-/
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

variable {R : Type*} [CommRing R] [Fintype R] {I : Type*} [Fintype I]

namespace LineInternal

def scarcePair (χ : Coloring R) (θ : ℝ) (P : Pt R → Prop) (x y : Pt R) : Prop :=
  χ x = 1 ∧ χ y = 2 ∧ P (y-x) ∧ share χ x (y-x) 1 ≤ θ ∧ share χ x (y-x) 2 ≤ θ

def pairCost (χ : Coloring R) (θ : ℝ) (P : Pt R → Prop) : ℝ :=
  𝔼 x, 𝔼 y, flag (scarcePair χ θ P x y)

def firstUnit (v : Pt R) : Prop := IsUnit v.1
def secondUnit (v : Pt R) : Prop := IsUnit v.2

def scarceProduct (χ : Coloring R) (θ : ℝ) (x u : Pt R) : ℝ :=
  flag (share χ x u 1 ≤ θ ∧ share χ x u 2 ≤ θ) * share χ x u 1 * share χ x u 2

omit [CommRing R] in
/-- The two abscissae are exposed first, followed by the two ordinates. -/
theorem disintegrate (f : Pt R → Pt R → ℝ) :
    (𝔼 x, 𝔼 y, f x y) =
      𝔼 a : R, 𝔼 b : R, 𝔼 z : Pt R, f (a,z.1) (b,z.2) := by
  simp only [expect_prod]
  exact Finset.expect_congr rfl (fun a _ => expect_swap (fun h b => 𝔼 k, f (a,h) (b,k)))

def graphPt (q : Pt R) (a : R) : Pt R := (a,q.1+a*q.2)
def graphX (q : Pt R) : Pt R := (0,q.1)
def graphU (q : Pt R) : Pt R := (1,q.2)
def ordinates (a b : R) (q : Pt R) : Pt R := (q.1+a*q.2,q.1+b*q.2)

omit [Fintype R] in
theorem graphPt_eq (q : Pt R) (a : R) :
    graphPt q a = linePt (graphX q) (graphU q) a := by
  ext <;> simp [linePt,graphX,graphU,graphPt]

omit [Fintype R] in
theorem ord_inj {a b : R} (h : IsUnit (b-a)) :
    Function.Injective (ordinates a b) := by
  intro q t e
  have h₁ : q.1+a*q.2 = t.1+a*t.2 := congrArg Prod.fst e
  have h₂ : q.1+b*q.2 = t.1+b*t.2 := congrArg Prod.snd e
  have hs : q.2 = t.2 := h.mul_left_cancel (by linear_combination h₂ - h₁)
  rw [hs] at h₁
  exact Prod.ext (add_right_cancel h₁) hs

def drawGraph (χ : Coloring R) (θ : ℝ) (q : Pt R) (a b : R) : ℝ :=
  flag (share χ (graphX q) (graphU q) 1 ≤ θ ∧ share χ (graphX q) (graphU q) 2 ≤ θ) *
  flag (χ (graphPt q a) = 1) * flag (χ (graphPt q b) = 2)

theorem graph_avg (χ : Coloring R) (θ : ℝ) (q : Pt R) :
    (𝔼 a, 𝔼 b, drawGraph χ θ q a b) = scarceProduct χ θ (graphX q) (graphU q) := by
  unfold drawGraph scarceProduct
  simp only [graphPt_eq, ← Finset.mul_expect, ← Finset.expect_mul]
  rfl

theorem fixed_ab (χ : Coloring R) (θ : ℝ) (a b : R) :
    (𝔼 z : Pt R, flag (scarcePair χ θ firstUnit (a,z.1) (b,z.2))) ≤
      𝔼 q : Pt R, drawGraph χ θ q a b := by
  by_cases h : IsUnit (b-a)
  · rw [← expect_eq_of_injective _ (ord_inj h)
      (fun z => flag (scarcePair χ θ firstUnit (a,z.1) (b,z.2)))]
    apply expect_mono
    intro q
    change flag (scarcePair χ θ firstUnit (graphPt q a) (graphPt q b)) ≤ _
    have h₁ : firstUnit (graphPt q b - graphPt q a) := h
    have h₂ (j : Fin 4) : share χ (graphPt q a) (graphPt q b - graphPt q a) j =
        share χ (graphX q) (graphU q) j := by
      rw [graphPt_eq,graphPt_eq,share_pair _ _ _ h]
    unfold scarcePair drawGraph
    simp only [h₁, true_and, h₂, flag_and]
    exact le_of_eq (by ring)
  · apply expect_mono
    intro q
    have no : ¬scarcePair χ θ firstUnit (a,q.1) (b,q.2) := fun t => h t.2.2.1
    rw [flag_false no]
    exact mul_nonneg (mul_nonneg (flag_nn _) (flag_nn _)) (flag_nn _)

theorem first_pairs (χ : Coloring R) (θ : ℝ) :
    pairCost χ θ firstUnit ≤ 𝔼 q : Pt R, scarceProduct χ θ (graphX q) (graphU q) := by
  unfold pairCost
  rw [disintegrate]
  refine (expect_mono (fun a => expect_mono (fun b => fixed_ab χ θ a b))).trans_eq ?_
  calc
    _ = 𝔼 a, 𝔼 q, 𝔼 b, drawGraph χ θ q a b :=
      Finset.expect_congr rfl (fun a _ => expect_swap (fun b q => drawGraph χ θ q a b))
    _ = 𝔼 q, 𝔼 a, 𝔼 b, drawGraph χ θ q a b :=
      expect_swap (fun a q => 𝔼 b, drawGraph χ θ q a b)
    _ = _ := Finset.expect_congr rfl (fun q _ => graph_avg χ θ q)

theorem first_wgt (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (χ : I → Coloring R)
    {θ L : ℝ} (hl : ∀ x u : Pt R, wgt w (fun i => scarceProduct (χ i) θ x u * area (χ i) 3) ≤ L) :
    wgt w (fun i => pairCost (χ i) θ firstUnit * area (χ i) 3) ≤ L := by
  have f (i : I) := mul_le_mul_of_nonneg_right (first_pairs (χ i) θ)
    (show 0 ≤ area (χ i) 3 from prob_nn _)
  refine (wgt_mono hw f).trans ?_
  simp only [Finset.expect_mul, wgt_expect]
  exact upper (fun q => hl (graphX q) (graphU q))

omit [CommRing R] in
theorem area_swap (χ : Coloring R) (i : Fin 4) : area (χ ∘ Prod.swap) i = area χ i :=
  Fintype.expect_equiv (Equiv.prodComm R R) _ _ (fun _ => rfl)

theorem share_swap (χ : Coloring R) (x u : Pt R) (i : Fin 4) :
    share (χ ∘ Prod.swap) x u i = share χ x.swap u.swap i := rfl

theorem cost_swap (χ : Coloring R) (θ : ℝ) :
    pairCost χ θ secondUnit = pairCost (χ ∘ Prod.swap) θ firstUnit := by
  unfold pairCost
  refine Fintype.expect_equiv (Equiv.prodComm R R) _ _ fun x => ?_
  exact Fintype.expect_equiv (Equiv.prodComm R R) _ _ fun _ => rfl

theorem second_wgt (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (χ : I → Coloring R)
    {θ L : ℝ} (hl : ∀ x u : Pt R, wgt w (fun i => scarceProduct (χ i) θ x u * area (χ i) 3) ≤ L) :
    wgt w (fun i => pairCost (χ i) θ secondUnit * area (χ i) 3) ≤ L := by
  have h : ∀ x u : Pt R, wgt w (fun i =>
      scarceProduct (χ i ∘ Prod.swap) θ x u * area (χ i ∘ Prod.swap) 3) ≤ L := by
    intro x u
    simp only [area_swap, scarceProduct, share_swap]
    exact hl x.swap u.swap
  have q := first_wgt w hw _ h
  simp only [area_swap] at q
  simp only [cost_swap]
  exact q

theorem both_pairs (χ : Coloring R) (θ : ℝ) :
    pairCost χ θ prim ≤ pairCost χ θ firstUnit + pairCost χ θ secondUnit := by
  unfold pairCost
  rw [← Finset.expect_add_distrib]
  refine expect_mono (fun x => ?_)
  rw [← Finset.expect_add_distrib]
  apply expect_mono
  intro y
  refine le_trans (flag_mono ?_) (flag_or_le _ _)
  rintro ⟨a,b,c|c,d⟩
  · exact Or.inl ⟨a,b,c,d⟩
  · exact Or.inr ⟨a,b,c,d⟩
end LineInternal

open LineInternal

/-- Equation (5) for one ring. The assumed bound is equation (4) on
each line. No local ring assumption is needed for the graph argument. -/
theorem line_primitive_le (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (χ : I → Coloring R)
    {θ L : ℝ} (hl : ∀ x u : Pt R, wgt w (fun i =>
      flag (share (χ i) x u 1 ≤ θ ∧ share (χ i) x u 2 ≤ θ) *
        share (χ i) x u 1 * share (χ i) x u 2 * area (χ i) 3) ≤ L) :
    wgt w (fun i => (𝔼 x : Pt R, 𝔼 y : Pt R,
      flag (χ i x = 1 ∧ χ i y = 2 ∧ prim (y-x) ∧
        share (χ i) x (y-x) 1 ≤ θ ∧ share (χ i) x (y-x) 2 ≤ θ)) * area (χ i) 3) ≤ 2*L := by
  have f (i : I) := mul_le_mul_of_nonneg_right (both_pairs (χ i) θ)
    (show 0 ≤ area (χ i) 3 from prob_nn _)
  refine (wgt_mono hw f).trans ?_
  simp only [add_mul,wgt_add]
  rw [two_mul]
  exact add_le_add (first_wgt w hw χ hl) (second_wgt w hw χ hl)

#print axioms line_primitive_le
end ConcreteF.Final
