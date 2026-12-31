import FROdd
import FRLastTight

/-!
# Tight bound on the charge of exceptional colorings

Averaging the bad-event bound directly on each draw yields coefficient
one. The second consequence recovers the coefficient two of the paper.
-/
open scoped Classical BigOperators
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse RationalSections.Compactness
noncomputable section
namespace ConcreteF.Final
variable {A I R : Type*} [CommRing R] [Fintype R] [Fintype A] [Fintype I]

theorem odd_bound_direct {X : A → Hesse → Pt R} (law : DrawLaw X)
    (w : I → ℝ) (hw : ∀ r, 0 ≤ w r) (χ : I → Coloring R)
    {d η θ h T S L B : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hθ : 0 ≤ θ) (hh : 0 < h)
    (hηd : η ≤ d) (hhθ : h ≤ θ) (hR : nonunitRate R ≤ 1/2)
    (hT : 0 ≤ T) (hS : 0 ≤ S) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hyp : ∀ p : Paint, OddMoments w (fun r => recol p (χ r)) d θ h T S L B) :
    (𝔼 a, mass w (fun r => oddGood (χ r) (X a))) ≤
      2592 * (2*S + (2*η/d + 4*θ/η + 4*θ + 8*h/η)*T + 4*L + B) := by
  refine Odd.all_namings X w hw χ (θ := θ) hηd (by positivity) ?_
  intro p i j k gen
  obtain ⟨im,km,col,_⟩ := partner_data i k gen.2.1
  exact Odd.six_bound law w hw _ hd hη hθ hh hR (hyp p) i j k gen
    (last_bound_direct w hw _ law hh hhθ hη hB (hyp p).badMass i j k _ gen im km col)

theorem odd_bound_paper {X : A → Hesse → Pt R} (law : DrawLaw X)
    (w : I → ℝ) (hw : ∀ r, 0 ≤ w r) (χ : I → Coloring R)
    {d η θ h T S L B : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hθ : 0 ≤ θ) (hh : 0 < h)
    (hηd : η ≤ d) (hhθ : h ≤ θ) (hR : nonunitRate R ≤ 1/2)
    (hT : 0 ≤ T) (hS : 0 ≤ S) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hyp : ∀ p : Paint, OddMoments w (fun r => recol p (χ r)) d θ h T S L B) :
    (𝔼 a, mass w (fun r => oddGood (χ r) (X a))) ≤
      2592 * (2*S + (2*η/d + 4*θ/η + 4*θ + 8*h/η)*T + 4*L + 2*B) := by
  refine (odd_bound_direct law w hw χ hd hη hθ hh hηd hhθ hR hT hS hL hB hyp).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add le_rfl (by linarith only [hB])

#print axioms odd_bound_direct
#print axioms odd_bound_paper
end ConcreteF.Final
