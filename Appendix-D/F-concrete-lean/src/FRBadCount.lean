import FRBadFour

/-!
# The last transversal, integration and the bad-region bound

Only the two-dimensional affine mixing test remains as an input in this
module. FRBad discharges it using FRMix.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final.Star
open Ring (inverse)
variable {R : Type*} [CommRing R] [Fintype R]
  {I : Type*} [Fintype I] {h e : ℝ} {χ : Coloring R} {x u v : Pt R}

/-- A low probability for the final parameter can occur only on a small
fraction of the original four-parameter domain. -/
theorem extra_tail (mix : Mixing R) (hh : 0 < h)
    (hwQ : 2^16 * nonunitRate R ≤ h^10)
    (hc : bad χ x u v h) {i : R} (hi : rich χ x u v h i) :
    prob (fun a : Quad R => Domain a ∧ prob (extra χ x u v i a) < h^2/2) ≤ h^6/1024 := by
  let S (w : R) := χ (linePt x u w) = 2
  let T (w : R) := χ (linePt x (v+i•u) w) = 0
  let P (b : Quad R) := shortage S T h b.1
  have bound : prob P = prob (shortage S T h) := by
    rw [prob_prod]
    simp only [prob,P,Fintype.expect_const]
  calc
    _ ≤ prob P := by
      apply prob_le_of_injOn rfl _ coord
      · exact coord_inj.mono fun _ hq => hq.1
      · exact fun _ hq => hq.2
    _ = prob (shortage S T h) := bound
    _ ≤ 4 * nonunitRate R / h^4 := mix S T hh hc.2.2.1 hi.1
    _ ≤ h^6/1024 := by
      field_simp
      linarith only [hwQ, pow_pos hh 10]

theorem five_lower (mix : Mixing R) (hh : 0 < h) (h1 : h ≤ 1)
    (hwQ : 2^16 * nonunitRate R ≤ h^10)
    (hc : bad χ x u v h) {i : R} (hi : rich χ x u v h i) :
    h^8 / 2^11 ≤ prob (fun z : Quad R × R => hit χ x u v i z.1 z.2) := by
  let E (a : Quad R) := Domain a ∧ prob (extra χ x u v i a) < h^2/2
  let P (a : Quad R) := four χ x u v i a ∧ ¬ E a
  have hP : h^6 / 1024 ≤ prob P := by
    apply le_trans _ (erase (four χ x u v i) E)
    have hE : prob E ≤ h^6 / 1024 := extra_tail mix hh hwQ hc hi
    linarith only [hE, four_lower mix hh h1 hwQ hc hi]
  calc
    _ = h^6/1024 * (h^2/2) := by ring
    _ ≤ prob P * (h^2/2) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ ≤ _ := by
      apply fiber_lower
      intro a hq
      have av : h^2/2 ≤ prob (extra χ x u v i a) :=
        le_of_not_gt fun l => hq.2 ⟨domain_of_four hq.1, l⟩
      exact av.trans (prob_mono fun _ hw => ⟨hc.1, hq.1, hw⟩)

abbrev Draw (R : Type*) := R × Quad R × R

def occurs (χ : Coloring R) (x u v : Pt R) (d : Draw R) :=
  hit χ x u v d.1 d.2.1 d.2.2

theorem six_lower (mix : Mixing R) (hh : 0 < h) (h1 : h ≤ 1)
    (hwQ : 2^16 * nonunitRate R ≤ h^10)
    (hc : bad χ x u v h) :
    h^9 / 2^11 ≤ prob (occurs χ x u v) := by
  calc
    _ = h * (h^8/2^11) := by ring
    _ ≤ prob (rich χ x u v h) * (h^8/2^11) :=
      mul_le_mul_of_nonneg_right hc.2.2.2 (by positivity)
    _ ≤ _ := fiber_lower _ _ _ (fun _ hi => five_lower mix hh h1 hwQ hc hi)

omit [Fintype R] in
/-- The parameters are chosen independently of the coloring. Therefore
one common weight bound applies to all colorings at any fixed draw. -/
theorem occurs_mass (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) (χ : I → Coloring R)
    (he : 0 ≤ e)
    (tests : ∀ x U V : Pt R, basis U V → ∀ l m r : R,
      mass w (fun j => star (χ j) x U V l m r) ≤ 8*e)
    (x u v : Pt R) (huv : basis u v) (d : Draw R) :
    mass w (fun j => occurs (χ j) x u v d) ≤ 8*e := by
  rcases d with ⟨i,a,b⟩
  change mass w (fun j => hit (χ j) x u v i a b) ≤ 8*e
  by_cases ha : Domain a
  · apply le_trans _ (tests x _ _ (ha.unit_basis i huv) (la a) (mu a) (b * inverse (sig a)))
    exact mass_mono hw fun _ H => hit_star H
  · have z (j : I) : ¬hit (χ j) x u v i a b := fun hj => ha (domain_of_four hj.2.1)
    simp only [mass, flag_false (z _), mul_zero, Finset.sum_const_zero]
    positivity

theorem bound_of_mixing (mix : Mixing R)
    (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) (χ : I → Coloring R)
    (hh : 0 < h) (h1 : h ≤ 1) (hwQ : 2^16 * nonunitRate R ≤ h^10) (he : 0 ≤ e)
    (tests : ∀ x U V : Pt R, basis U V → ∀ l m r : R,
      mass w (fun j => star (χ j) x U V l m r) ≤ 8*e)
    (x u v : Pt R) (huv : basis u v) :
    mass w (fun j => bad (χ j) x u v h) ≤ 2^14 * (h^9)⁻¹ * e := by
  let F (j : I) := flag (bad (χ j) x u v h)
  let P (j : I) := occurs (χ j) x u v
  have lp (j : I) : F j * (h^9/2^11) ≤ prob (P j) := by
    by_cases hb : bad (χ j) x u v h
    · rw [show F j = 1 from flag_true hb, one_mul]
      exact six_lower mix hh h1 hwQ hb
    rw [show F j = 0 from flag_false hb, zero_mul]
    exact prob_nn _
  have total : mass w (fun j => bad (χ j) x u v h) * (h^9/2^11) ≤ 8*e := by
    change wgt w F * (h^9/2^11) ≤ 8*e
    rw [← wgt_mul]
    refine (wgt_mono hw lp).trans ?_
    rw [mass_expect w P]
    exact Finset.expect_le Finset.univ_nonempty (fun d _ => occurs_mass w hw χ he tests x u v huv d)
  apply le_of_mul_le_mul_right _ (show 0 < h^9 / 2^11 by positivity)
  exact total.trans_eq (by field_simp; ring)

#print axioms six_lower
#print axioms bound_of_mixing
end ConcreteF.Final.Star
