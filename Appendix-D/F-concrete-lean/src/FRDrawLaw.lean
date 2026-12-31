import FRDrawHalf
import FRDrawPartner

/-!
# Uniform admissible matrices give a DrawLaw

On the retained domain the first three coordinates are the requested
affine points. For the partner estimate, the first scalar coordinate is
the line parameter itself, by an injection. This gives a factor two in
both inequalities, and we weaken the second one to four for DrawLaw.
-/
open scoped Classical Matrix BigOperators
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final
variable {R : Type*} [CommRing R] [Fintype R] {ζ : R}

namespace Chart

theorem sampled_triple (hz : ζ^2 + ζ + 1 = 0) (hp : 1/2 ≤ prob (retained ζ))
    {i j k : Hesse} (g : general i j k)
    (f : Pt R → Pt R → Pt R → ℝ) (nn : ∀ x y z, 0 ≤ f x y z) :
    (𝔼 M : DrawMatrices ζ, f (drawPt ζ M.val i) (drawPt ζ M.val j) (drawPt ζ M.val k)) ≤
    2 * (𝔼 x : Pt R, 𝔼 y : Pt R, 𝔼 z : Pt R,
      flag (prim (y-x) ∧ basis (y-x) (z-x)) * f x y z) := by
  let lift := fun M : DrawMatrices ζ => coords ζ i j k M.val
  let F : Data R → ℝ := fun p =>
    let x := p.1
    let y := p.2.1
    let z := p.2.2.1
    flag (prim (y-x) ∧ basis (y-x) (z-x)) * f x y z
  have fn (p : Data R) : 0 ≤ F p := mul_nonneg (flag_nn _) (nn _ _ _)
  have same (M : DrawMatrices ζ) :
      F (lift M) = f (drawPt ζ M.val i) (drawPt ζ M.val j) (drawPt ζ M.val k) := by
    unfold lift
    rw [coords_of_retained i j k M.property]
    simp only [F, flag_true (And.intro (draw_prim M.property g.1) (draw_basis hz M.property g)),
      one_mul]
  have ub := conditioned (retained ζ) hp (card_data R) lift
    ((coords_inj hz g).comp Subtype.val_injective) F fn
  simp only [same] at ub
  exact ub.trans_eq (by simp only [F,Data,expect_prod,Fintype.expect_const])

theorem sampled_partner (hz : ζ^2 + ζ + 1 = 0) (hp : 1/2 ≤ prob (retained ζ))
    {i j k m : Hesse} (g : general i j k) (im : i ≠ m) (jm : j ≠ m) (bad : ¬general i j m)
    (f : Pt R → Pt R → Pt R → Pt R → ℝ) (nn : ∀ x y z t, 0 ≤ f x y z t) :
    (𝔼 M : DrawMatrices ζ, f (drawPt ζ M.val i) (drawPt ζ M.val j)
        (drawPt ζ M.val k) (drawPt ζ M.val m)) ≤
    2 * (𝔼 x : Pt R, 𝔼 y : Pt R, 𝔼 z : Pt R, 𝔼 s : R,
      flag (prim (y-x) ∧ prim (z-x) ∧ basis (y-x) (z-x)) * f x y z (linePt x (y-x) s)) := by
  obtain ⟨a,b,inj,hit⟩ := partner_sampling hz g im jm bad
  let lift := fun M : DrawMatrices ζ => partnerCoords ζ i j k a b M.val
  let F : Data R → ℝ := fun p =>
    let x := p.1
    let y := p.2.1
    let z := p.2.2.1
    let s := p.2.2.2.1
    flag (prim (y-x) ∧ prim (z-x) ∧ basis (y-x) (z-x)) * f x y z (linePt x (y-x) s)
  have fn (p : Data R) : 0 ≤ F p := mul_nonneg (flag_nn _) (nn _ _ _ _)
  have same (M : DrawMatrices ζ) :
      F (lift M) = f (drawPt ζ M.val i) (drawPt ζ M.val j)
        (drawPt ζ M.val k) (drawPt ζ M.val m) := by
    rw [hit M]
    simp only [F,lift,partnerCoords, flag_true (And.intro (draw_prim M.property g.1)
      (And.intro (draw_prim M.property g.2.1) (draw_basis hz M.property g))), one_mul]
  have ub := conditioned (retained ζ) hp (card_data R) lift inj F fn
  simp only [same] at ub
  exact ub.trans_eq (by simp only [F,Data,expect_prod,Fintype.expect_const])

end Chart

theorem drawLaw (hz : ζ^2 + ζ + 1 = 0) (small : 2^16 * nonunitRate R ≤ 1) :
    DrawLaw (fun M : DrawMatrices ζ => drawPt ζ M.val) where
  triple _ _ _ g f nn := Chart.sampled_triple hz (retained_half hz small) g f nn
  partner _ _ _ _ g im jm bad f nn := by
    refine (Chart.sampled_partner hz (retained_half hz small) g im jm bad f nn).trans ?_
    apply mul_le_mul_of_nonneg_right (by norm_num)
    exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
      Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
      mul_nonneg (flag_nn _) (nn _ _ _ _)

#print axioms drawLaw
end ConcreteF.Final
