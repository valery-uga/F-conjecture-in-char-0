import FRLast

/-!
# A sharper coefficient for exceptional points

The estimate for exceptional colors holds for each fixed x,y. We may
discard their mass in the actual draw, before comparing the nonexceptional
part to the full affine sample. This avoids paying the draw's domination
factor for the error term.
-/

open scoped Classical BigOperators
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final

variable {R : Type*} [CommRing R] [Fintype R]
variable {A I : Type*} [Fintype I] [Fintype A]

namespace Last

def goodPart (χ : Coloring R) (x y z t : Pt R) (θ η h : ℝ) : Prop :=
  lastCase χ x y z t θ η ∧ ¬excess χ h x y

def goodContribution (χ : Coloring R) (θ η h : ℝ) (x y : Pt R) :=
  𝔼 z, 𝔼 s, flag (prim (z-x) ∧ prim (y-x) ∧ basis (z-x) (y-x)) *
    flag (goodPart χ x y z (linePt x (z-x) s) θ η h)

theorem goodContribution_le (χ : Coloring R) {h θ η : ℝ} (h0 : 0 ≤ h) (hθ : h ≤ θ)
    (hη : 0 < η) (x y : Pt R) :
    goodContribution χ θ η h x y ≤
       (2*h/η) * (flag (χ x = 1) * flag (χ y = 2) * area χ 3) := by
  by_cases hx : excess χ h x y
  · simp only [goodContribution, goodPart, hx, not_true_eq_false, and_false,
      flag_false (not_false), mul_zero, Fintype.expect_const]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) h0) hη.le)
      (mul_nonneg (mul_nonneg (flag_nn _) (flag_nn _)) (prob_nn _))
  have p := contribution_split χ h0 hθ hη x y
  rw [flag_false hx,add_zero] at p
  simpa only [goodContribution, goodPart, contribution, observed, hx, not_false_eq_true,
    and_true] using p

theorem goodDraw {X : A → Hesse → Pt R} (law : DrawLaw X)
    (i j k m : Hesse) (gen : general i j k) (im : i ≠ m) (km : k ≠ m)
    (col : ¬general i k m) (χ : Coloring R) {h θ η : ℝ} (h0 : 0 ≤ h) (hθ : h ≤ θ)
    (hη : 0 < η) :
    prob (fun a => goodPart χ (X a i) (X a j) (X a k) (X a m) θ η h) ≤
      8*h/η * (area χ 1 * area χ 2 * area χ 3) := by
  have p := law.partner i k j m (swap_general _ _ _ gen) im km col
    (fun x z y t => flag (goodPart χ x y z t θ η h)) (fun _ _ _ _ => flag_nn _)
  have p' : prob (fun a => goodPart χ (X a i) (X a j) (X a k) (X a m) θ η h) ≤
      4 * (𝔼 x, 𝔼 y, goodContribution χ θ η h x y) := by
    refine p.trans_eq (congrArg (fun u : ℝ => 4 * u) ?_)
    apply Finset.expect_congr rfl
    intro x _
    exact expect_swap _
  have q := expect_mono (fun x => expect_mono fun y => goodContribution_le χ h0 hθ hη x y)
  refine (p'.trans (mul_le_mul_of_nonneg_left q (by norm_num))).trans_eq ?_
  simp only [← Finset.mul_expect, ← Finset.expect_mul, area, prob]
  ring

theorem excess_at (w : I → ℝ) (hw : ∀ r, 0 ≤ w r) (χ : I → Coloring R)
    {h B : ℝ} (hB : 0 ≤ B)
    (badBound : ∀ x u v, basis u v → mass w (fun r => bad (χ r) x u v h) ≤ B)
    (x y : Pt R) :
    mass w (fun r => excess (χ r) h x y) ≤ B := by
  by_cases hu : prim (y-x)
  · exact (mass_mono hw fun r h' => h'.2).trans
      (badBound x (y-x) (complement (y-x)) (complement_basis hu))
  simpa [mass, excess, hu] using hB

end Last

/-- Discard excess at each actual draw and use the partner comparison
only for the remaining colorings. -/
theorem last_bound_direct (w : I → ℝ) (hw : ∀ r, 0 ≤ w r) (χ : I → Coloring R)
    {X : A → Hesse → Pt R} (law : DrawLaw X) {h θ η B : ℝ}
    (hpos : 0 < h) (hθ : h ≤ θ) (hη : 0 < η) (hB : 0 ≤ B)
    (badBound : ∀ x u v, basis u v → mass w (fun r => bad (χ r) x u v h) ≤ B)
    (i j k m : Hesse) (gen : general i j k) (im : i ≠ m) (km : k ≠ m)
    (col : ¬general i k m) :
    wgt w (fun r => prob fun a =>
      lastCase (χ r) (X a i) (X a j) (X a k) (X a m) θ η) ≤
      8*h/η * wgt w (fun r => area (χ r) 1 * area (χ r) 2 * area (χ r) 3) + B := by
  let G := fun r a => Last.goodPart (χ r) (X a i) (X a j) (X a k) (X a m) θ η h
  let E := fun r a => Last.excess (χ r) h (X a i) (X a j)
  have both (r : I) :
      prob (fun a => lastCase (χ r) (X a i) (X a j) (X a k) (X a m) θ η) ≤
        prob (G r) + prob (E r) := by
    refine le_trans ?_ (prob_union_le (G r) (E r))
    apply prob_mono
    intro a ha
    exact or_iff_not_imp_right.mpr fun hn => ⟨ha,hn⟩
  have good := wgt_mono hw (fun r =>
    Last.goodDraw law i j k m gen im km col (χ r) hpos.le hθ hη)
  rw [mul_wgt] at good
  have small : wgt w (fun r => prob (E r)) ≤ B := by
    rw [mass_expect]
    by_cases ne : Nonempty A
    · apply Finset.expect_le Finset.univ_nonempty
      intro a _
      exact Last.excess_at w hw χ hB badBound _ _
    let : IsEmpty A := not_nonempty_iff.mp ne
    simpa [Fintype.expect_eq_sum_div_card] using hB
  have a := wgt_mono hw both
  rw [wgt_add] at a
  exact a.trans (add_le_add good small)

/-- The coefficient used in row 6 of the paper's estimate (8). -/
theorem last_bound_tight (w : I → ℝ) (hw : ∀ r, 0 ≤ w r) (χ : I → Coloring R)
    {X : A → Hesse → Pt R} (law : DrawLaw X) {h θ η B : ℝ}
    (hpos : 0 < h) (hθ : h ≤ θ) (hη : 0 < η) (hB : 0 ≤ B)
    (badBound : ∀ x u v, basis u v → mass w (fun r => bad (χ r) x u v h) ≤ B)
    (i j k m : Hesse) (gen : general i j k) (im : i ≠ m) (km : k ≠ m)
    (col : ¬general i k m) :
    wgt w (fun r => prob fun a =>
      lastCase (χ r) (X a i) (X a j) (X a k) (X a m) θ η) ≤
      8*h/η * wgt w (fun r => area (χ r) 1 * area (χ r) 2 * area (χ r) 3) + 2*B :=
  (last_bound_direct w hw χ law hpos hθ hη hB badBound i j k m gen im km col).trans
    (add_le_add le_rfl (by linarith))

#print axioms last_bound_direct
#print axioms last_bound_tight

end ConcreteF.Final
