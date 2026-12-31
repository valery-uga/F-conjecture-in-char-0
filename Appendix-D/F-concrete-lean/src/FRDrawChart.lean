import FRDrawHesse

/-!
# Replacing columns by affine points and last coordinates

On the unit domain this is the usual normalization. On its complement
we keep both raw coordinates, so the transformation on all matrices is
a bijection whenever the three input columns form a basis.
-/
open scoped Classical Matrix
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final
variable {R : Type*} [CommRing R] {ζ : R}

def rawCol (x : Pt R) (d : R) : Vec3 R := ![d * x.1, d * x.2, d]

theorem rawCol_normPt {u : Vec3 R} (hu : IsUnit (u 2)) :
    rawCol (normPt u) (u 2) = u := by
  funext i
  fin_cases i
  · change u 2 * (Ring.inverse (u 2) * u 0) = u 0
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  · change u 2 * (Ring.inverse (u 2) * u 1) = u 1
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  · rfl

theorem normalized_det {u v w : Vec3 R} (a : IsUnit (u 2)) (b : IsUnit (v 2))
    (c : IsUnit (w 2)) :
    (tripleMat u v w).det =
    u 2 * v 2 * w 2 * det2 (normPt v - normPt u) (normPt w - normPt u) := by
  have aux (x y z : Pt R) (r s t : R) :
      (tripleMat (rawCol x r) (rawCol y s) (rawCol z t)).det =
        r * s * t * det2 (y-x) (z-x) := by
    rw [Matrix.det_fin_three]
    simp [tripleMat, rawCol, det2]
    ring
  have h := aux (normPt u) (normPt v) (normPt w) (u 2) (v 2) (w 2)
  rwa [rawCol_normPt a, rawCol_normPt b, rawCol_normPt c] at h

theorem draw_det {M : Mat3 R} {i j k : Hesse}
    (a : IsUnit ((M *ᵥ hcol ζ i) 2)) (b : IsUnit ((M *ᵥ hcol ζ j) 2))
    (c : IsUnit ((M *ᵥ hcol ζ k) 2)) :
    M.det * (tripleMat (hcol ζ i) (hcol ζ j) (hcol ζ k)).det =
    (M *ᵥ hcol ζ i) 2 * (M *ᵥ hcol ζ j) 2 * (M *ᵥ hcol ζ k) 2 *
      det2 (drawPt ζ M j - drawPt ζ M i) (drawPt ζ M k - drawPt ζ M i) := by
  rw [← Matrix.det_mul, tripleMat_mul]
  exact normalized_det a b c

private theorem unit_left {a b : R} (h : IsUnit (a*b)) : IsUnit a := by
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp h
  exact isUnit_iff_exists_inv.mpr ⟨b*c, by rwa [← mul_assoc]⟩

theorem draw_basis (hz : ζ^2+ζ+1=0) {M : Mat3 R} (hm : retained ζ M)
    {i j k : Hesse} (g : general i j k) :
    basis (drawPt ζ M j - drawPt ζ M i) (drawPt ζ M k - drawPt ζ M i) := by
  have hu := hm.1.mul (hcol_general hz g)
  rw [draw_det (hm.2.1 i) (hm.2.1 j) (hm.2.1 k), mul_comm] at hu
  exact unit_left hu

theorem draw_prim {M : Mat3 R} (hm : retained ζ M)
    {i j : Hesse} (h : i ≠ j) : prim (drawPt ζ M j - drawPt ζ M i) :=
  Or.inl (hm.2.2 _ _ h)

theorem det_unit_of_basis {M : Mat3 R} {i j k : Hesse}
    (a : IsUnit ((M *ᵥ hcol ζ i) 2)) (b : IsUnit ((M *ᵥ hcol ζ j) 2))
    (c : IsUnit ((M *ᵥ hcol ζ k) 2))
    (B : basis (drawPt ζ M j - drawPt ζ M i) (drawPt ζ M k - drawPt ζ M i)) :
    IsUnit M.det := by
  apply unit_left (b := (tripleMat (hcol ζ i) (hcol ζ j) (hcol ζ k)).det)
  rw [draw_det a b c]
  exact ((a.mul b).mul c).mul B

namespace Chart

abbrev Data (R : Type*) := Pt R × Pt R × Pt R × R × R × R

def patch (u : Vec3 R) : Pt R := if IsUnit (u 2) then normPt u else (u 0, u 1)

theorem patch_inj {u v : Vec3 R} (e : patch u = patch v) (d : u 2 = v 2) : u = v := by
  by_cases h : IsUnit (u 2)
  · have h' := d ▸ h
    rw [patch, patch, if_pos h, if_pos h'] at e
    exact (rawCol_normPt h).symm.trans
      ((congrArg₂ rawCol e d).trans (rawCol_normPt h'))
  · have h' : ¬IsUnit (v 2) := d ▸ h
    rw [patch, patch, if_neg h, if_neg h'] at e
    funext i
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
    · exact d

def coords (ζ : R) (i j k : Hesse) (M : Mat3 R) : Data R :=
  let u := M *ᵥ hcol ζ i
  let v := M *ᵥ hcol ζ j
  let w := M *ᵥ hcol ζ k
  (patch u, patch v, patch w, u 2, v 2, w 2)

theorem coords_inj (hz : ζ^2 + ζ + 1 = 0) {i j k : Hesse} (g : general i j k) :
    Function.Injective (coords ζ i j k) := by
  intro M N e
  simp only [coords, Prod.mk.injEq] at e
  obtain ⟨x,y,z,r,s,t⟩ := e
  exact tripleMat_eq (hcol_general hz g) (patch_inj x r) (patch_inj y s) (patch_inj z t)

theorem coords_of_retained (i j k : Hesse) {M : Mat3 R} (hm : retained ζ M) :
    coords ζ i j k M =
    (drawPt ζ M i, drawPt ζ M j, drawPt ζ M k,
     (M *ᵥ hcol ζ i) 2, (M *ᵥ hcol ζ j) 2, (M *ᵥ hcol ζ k) 2) := by
  simp only [coords,patch,drawPt,if_pos (hm.2.1 _)]

variable [Fintype R]

theorem card_data (R : Type*) [Fintype R] :
    Fintype.card (Mat3 R) = Fintype.card (Data R) := by
  rw [← Fintype.card_congr (Matrix.of : (Fin 3 → Fin 3 → R) ≃ Mat3 R)]
  simp only [Data, Pt, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

theorem coords_bijective (hz : ζ^2 + ζ + 1 = 0) {i j k : Hesse} (g : general i j k) :
    Function.Bijective (coords ζ i j k) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨coords_inj hz g, card_data R⟩

end Chart
#print axioms draw_basis
#print axioms Chart.coords_bijective
end ConcreteF.Final
