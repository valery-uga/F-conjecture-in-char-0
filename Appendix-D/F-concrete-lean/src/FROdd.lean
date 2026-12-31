import FROddUnion
import FRLine
import FRLast

/-!
# A one-ring upper bound for the odd part of the Hesse estimate

This applies to the actual finite quotients, using the four moment
bounds for each naming. The bound on the mass of bad colorings is an
input here. It is obtained separately from the forbidden star test.
-/
open scoped Classical BigOperators
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse RationalSections.Compactness
noncomputable section
namespace ConcreteF.Final
variable {A I R : Type*} [CommRing R] [Fintype R] [Fintype A] [Fintype I]

namespace Odd

/-- Sum the six terms at one ordered triple. The last summand is given
separately so either of the partner estimates can be used. -/
theorem six_bound {X : A → Hesse → Pt R} (law : DrawLaw X)
    (w : I → ℝ) (hw : ∀ r, 0 ≤ w r) (χ : I → Coloring R)
    {d η θ h T S L B E : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hθ : 0 ≤ θ) (hh : 0 < h)
    (hR : nonunitRate R ≤ 1/2)
    (hyp : OddMoments w χ d θ h T S L B)
    (i j k : Hesse) (gen : general i j k)
    (final : wgt w (fun r => prob fun a =>
        lastCase (χ r) (X a i) (X a j) (X a k) (X a (partnerAt i k)) θ η) ≤
      8*h/η * wgt w (fun r => area (χ r) 1 * area (χ r) 2 * area (χ r) 3) + E) :
    wgt w (fun r => prob fun a => six (X a) (χ r) i j k d η θ) ≤
      2*S + (2*η/d + 4*θ/η + 4*θ + 8*h/η)*T + 4*L + E := by
  obtain ⟨im,jm,col,_⟩ := partner_data i j gen.1
  refine (union_six hw
    (fun r a => smallCase (χ r) (X a i) (X a j) (X a k) d)
    (fun r a => duplicate (χ r) (X a i) (X a j) (X a k) d η)
    (fun r a => smallLine (χ r) (X a i) (X a j) (X a k) η θ)
    (fun r a => scarce (χ r) (X a i) (X a j) (X a k) θ)
    (fun r a => firstCase (χ r) (X a i) (X a j) (X a k) (X a (partnerAt i j)) θ)
    (fun r a => lastCase (χ r) (X a i) (X a j) (X a k) (X a (partnerAt i k)) θ η)
    (small_bound law gen w hw χ d)
    (duplicate_bound law gen w hw χ hd hη.le)
    (line_case3 law gen w hw χ hη hθ hR)
    (line_case4 law gen w hw χ hyp.line)
    (first_bound law gen im jm col w hw χ hθ)
    final).trans ?_
  have raw := mul_le_mul_of_nonneg_left hyp.raw
    (show 0 ≤ 2*η/d + 4*θ/η + 4*θ + 8*h/η by positivity)
  linarith only [raw, hyp.small]

end Odd

/-- Final estimate, one ring. The 2592 choices include the six
namings and exactly the general ordered triples, counted in Lean. -/
theorem odd_bound {X : A → Hesse → Pt R} (law : DrawLaw X)
    (w : I → ℝ) (hw : ∀ r, 0 ≤ w r) (χ : I → Coloring R)
    {d η θ h T S L B : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hθ : 0 ≤ θ) (hh : 0 < h)
    (hηd : η ≤ d) (hhθ : h ≤ θ) (hR : nonunitRate R ≤ 1/2)
    (hT : 0 ≤ T) (hS : 0 ≤ S) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hyp : ∀ p : Paint, OddMoments w (fun r => recol p (χ r)) d θ h T S L B) :
    (𝔼 a, mass w (fun r => oddGood (χ r) (X a))) ≤
      2592 * oddCost d η θ h T S L B := by
  refine Odd.all_namings X w hw χ (θ := θ) hηd (by unfold oddCost; positivity) ?_
  intro p i j k gen
  obtain ⟨im,km,col,_⟩ := partner_data i k gen.2.1
  exact Odd.six_bound law w hw _ hd hη hθ hh hR (hyp p) i j k gen
    (last_bound w hw _ law hh hhθ hη hB (hyp p).badMass i j k _ gen im km col)

#print axioms Odd.six_bound
#print axioms odd_bound

end ConcreteF.Final
