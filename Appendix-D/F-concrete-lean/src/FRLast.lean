import FRLastLines

/-!
# The second-partner bound in the finite quotient

This proves row 6 of the finite odd-event estimate at one place.
DrawLaw.partner is used once, with the last two vertices interchanged.
The error B is a bound on the bad mass at each fixed triple x,u,v.
-/

open scoped Classical BigOperators
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final

variable {R : Type*} [CommRing R] [Fintype R]
variable {A I : Type*} [Fintype I] [Fintype A]

namespace Last

set_option maxHeartbeats 1800000 in
theorem swap_general : ∀ i j k : Hesse, general i j k → general i k j := by decide +kernel

theorem draw {X : A → Hesse → Pt R} (law : DrawLaw X)
    (i j k m : Hesse) (gen : general i j k) (im : i ≠ m) (km : k ≠ m)
    (col : ¬general i k m) (χ : Coloring R) (θ η : ℝ) :
    prob (fun a => lastCase χ (X a i) (X a j) (X a k) (X a m) θ η) ≤
    4 * (𝔼 x, 𝔼 y, contribution χ θ η x y) := by
  have p := law.partner i k j m (swap_general _ _ _ gen) im km col
    (fun x z y t => flag (lastCase χ x y z t θ η)) (fun _ _ _ _ => flag_nn _)
  refine p.trans_eq (congrArg (fun u : ℝ => 4 * u) ?_)
  exact Finset.expect_congr rfl fun x _ =>
    expect_swap (fun z y => 𝔼 s, observed χ θ η x y z s)

theorem contribution_mean (χ : Coloring R) {h θ η : ℝ} (h0 : 0 ≤ h) (hθ : h ≤ θ)
    (hη : 0 < η) :
    (𝔼 x, 𝔼 y, contribution χ θ η x y) ≤
      (2*h/η) * (area χ 1 * area χ 2 * area χ 3) +
        (𝔼 x, 𝔼 y, flag (excess χ h x y)) := by
  refine (expect_mono (fun x => expect_mono
    (fun y => contribution_split χ h0 hθ hη x y))).trans_eq ?_
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.expect_mul,
    area, prob, mul_assoc]

theorem average_excess (w : I → ℝ) (hw : ∀ r, 0 ≤ w r) (χ : I → Coloring R)
    {h B : ℝ} (hB : 0 ≤ B)
    (badBound : ∀ x u v, basis u v → mass w (fun r => bad (χ r) x u v h) ≤ B) :
    wgt w (fun r => 𝔼 x, 𝔼 y, flag (excess (χ r) h x y)) ≤ B := by
  rw [wgt_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  rw [wgt_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro y _
  change mass w (fun r => excess (χ r) h x y) ≤ B
  by_cases hu : prim (y-x)
  · exact (mass_mono hw fun r h' => h'.2).trans
      (badBound x (y-x) (complement (y-x)) (complement_basis hu))
  simpa [mass, excess, hu] using hB

end Last

/-- Integrate case 6 for a given ordered triple and the inactive partner
of its first and third points. The bound only uses the usual mixed mass
and the bound on the exceptional direction sets. -/
theorem last_bound (w : I → ℝ) (hw : ∀ r, 0 ≤ w r) (χ : I → Coloring R)
    {X : A → Hesse → Pt R} (law : DrawLaw X) {h θ η B : ℝ}
    (hpos : 0 < h) (hθ : h ≤ θ) (hη : 0 < η) (hB : 0 ≤ B)
    (badBound : ∀ x u v, basis u v → mass w (fun r => bad (χ r) x u v h) ≤ B)
    (i j k m : Hesse) (gen : general i j k) (im : i ≠ m) (km : k ≠ m)
    (col : ¬general i k m) :
    wgt w (fun r => prob fun a =>
      lastCase (χ r) (X a i) (X a j) (X a k) (X a m) θ η) ≤
      8*h/η * wgt w (fun r => area (χ r) 1 * area (χ r) 2 * area (χ r) 3) + 4*B := by
  have t := wgt_mono hw (fun r => (Last.draw law i j k m gen im km col (χ r) θ η).trans
    (mul_le_mul_of_nonneg_left (Last.contribution_mean (χ r) hpos.le hθ hη) (by norm_num)))
  rw [mul_wgt, wgt_add, mul_wgt] at t
  refine (t.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Last.average_excess w hw χ hB badBound)) (by norm_num))).trans_eq ?_
  ring

#print axioms Last.draw
#print axioms Last.contribution_mean
#print axioms Last.average_excess
#print axioms last_bound

end ConcreteF.Final
