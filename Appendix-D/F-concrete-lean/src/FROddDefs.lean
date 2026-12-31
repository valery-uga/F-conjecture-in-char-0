import FRBase

/-!
# The index sets and costs in the finite odd-event estimate

Use the incidence relation on the nine formal Hesse indices. Distinct
ordered triples not on a Hesse line are the only ones needed. The partner
on a line is determined by its two other indices, independently of the
placement or the colors.
-/

open RationalSections RationalSections.Rooted RationalSections.Blocks.IntegralHesse
open RationalSections.Compactness RationalSections.Localization
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

abbrev TripleIndex := {t : Hesse × Hesse × Hesse // general t.1 t.2.1 t.2.2}

def partnerAt (i j : Hesse) : Hesse := (-(i.1 + j.1), -(i.2 + j.2))

set_option maxHeartbeats 2500000 in
theorem number_of_triples : Fintype.card TripleIndex = 432 := by
  decide +kernel

set_option maxHeartbeats 2500000 in
theorem partner_data : ∀ i j : Hesse, i ≠ j →
    i ≠ partnerAt i j ∧ j ≠ partnerAt i j ∧ ¬general i j (partnerAt i j) ∧
    ∀ m : Hesse, i ≠ m → j ≠ m → ¬general i j m → m = partnerAt i j := by
  decide +kernel

abbrev Naming := Paint × TripleIndex

theorem total_namings : Fintype.card Naming ≤ 2592 := by
  rw [Fintype.card_prod, number_of_triples]
  exact Nat.mul_le_mul_right _ Blocks.paint_card_le

variable {R : Type*} [CommRing R] [Fintype R]
variable {I : Type*} [Fintype I]

def recol (p : Paint) (χ : Coloring R) : Coloring R := p.val ∘ χ

def oddGood (χ : Coloring R) (X : Hesse → Pt R) :=
  HesseLineRule (χ ∘ X) ∧ Blocks.parity (χ ∘ X)

def oddCost (d η θ h T S L B : ℝ) :=
  2*S + (2*η/d + 4*θ/η + 4*θ + 8*h/η)*T + 4*L + 4*B

/-- Estimates for a single naming. The four numbers can depend on the
ring. Their sum over the set of places will be controlled separately. -/
structure OddMoments (w : I → ℝ) (χ : I → Coloring R) (d θ h T S L B : ℝ) : Prop where
  raw : wgt w (fun r => area (χ r) 1 * area (χ r) 2 * area (χ r) 3) ≤ T
  small : wgt w (fun r =>
    flag (area (χ r) 1 ≤ d ∧ area (χ r) 2 ≤ d ∧ area (χ r) 3 ≤ d) *
      (area (χ r) 1 * area (χ r) 2 * area (χ r) 3)) ≤ S
  line : ∀ x u : Pt R,
    wgt w (fun r => flag (share (χ r) x u 1 ≤ θ ∧ share (χ r) x u 2 ≤ θ) *
      share (χ r) x u 1 * share (χ r) x u 2 * area (χ r) 3) ≤ L
  badMass : ∀ x u v : Pt R, basis u v → mass w (fun r => bad (χ r) x u v h) ≤ B

#print axioms number_of_triples
#print axioms partner_data
#print axioms total_namings
end ConcreteF.Final
