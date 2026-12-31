import FRDraw

/-!
# A sharper retention bound

The basic draw law only needs a half of all matrices. Here we recover the
constant of Note T, Section 3, with a small improvement. Count individual
denominators and unordered pairs just once. After they pass, the determinant
cost is at most one additional nonunit probability, by a fixed basis triple.
-/
open scoped Classical Matrix BigOperators
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final
namespace Chart

def num (i : Hesse) : ℕ := 3 * i.1.val + i.2.val

theorem num_inj : Function.Injective num := by
  intro i j
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  simp only [num, Prod.mk.injEq]
  omega

abbrev UnorderedPair := {p : Hesse × Hesse // num p.1 < num p.2}

theorem pair_card : Fintype.card UnorderedPair = 36 := by decide +kernel

variable {R : Type*} [CommRing R] [Fintype R] {ζ : R}

theorem denominator_cost (hz : ζ^2+ζ+1=0) (i : Hesse) :
    prob (fun M : Mat3 R => ¬IsUnit ((M *ᵥ hcol ζ i) 2)) ≤ nonunitRate R := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨k,g⟩ := third i j hj.symm
  refine (expect_of_bijective _ (coords_bijective hz g)
    (fun p => flag (¬IsUnit (p.2.2.2.1)))).trans_le ?_
  simp only [Data, expect_prod, Fintype.expect_const]
  exact le_rfl

def missedPair (ζ : R) (p : UnorderedPair) (M : Mat3 R) : Prop :=
  ¬IsUnit ((patch (M *ᵥ hcol ζ p.val.2)).1 - (patch (M *ᵥ hcol ζ p.val.1)).1)

theorem pair_cost (hz : ζ^2+ζ+1=0) (p : UnorderedPair) :
    prob (missedPair ζ p) ≤ nonunitRate R := by
  have ne : p.val.1 ≠ p.val.2 := fun h => p.property.ne (congrArg num h)
  obtain ⟨k,g⟩ := third _ _ ne
  refine (expect_of_bijective _ (coords_bijective hz g)
    (fun q => flag (¬IsUnit (q.2.1.1 - q.1.1)))).trans_le ?_
  rw [expect_prod]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  rw [expect_prod]
  simp only [Fintype.expect_const]
  exact (slope_cost x).le

def missedArea (ζ : R) (M : Mat3 R) : Prop :=
  let u := patch (M *ᵥ hcol ζ (0,0))
  let v := patch (M *ᵥ hcol ζ (0,1))
  let w := patch (M *ᵥ hcol ζ (1,0))
  IsUnit (v.1-u.1) ∧ ¬basis (v-u) (w-u)

theorem determinant_cost (hz : ζ^2+ζ+1=0) :
    prob (missedArea ζ) ≤ nonunitRate R := by
  have g : general (0,0) (0,1) (1,0) := by decide
  refine (expect_of_bijective _ (coords_bijective hz g)
    (fun q => flag (IsUnit (q.2.1.1 - q.1.1) ∧ ¬basis (q.2.1-q.1) (q.2.2.1-q.1)))).trans_le ?_
  rw [expect_prod]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  rw [expect_prod]
  apply Finset.expect_le Finset.univ_nonempty
  intro y _
  rw [expect_prod]
  simp only [Fintype.expect_const]
  exact area_cost x y

omit [Fintype R] in
theorem retained_of_pass {M : Mat3 R} (hd : ∀ i, IsUnit ((M *ᵥ hcol ζ i) 2))
    (hp : ∀ p, ¬missedPair ζ p M) (ha : ¬missedArea ζ M) :
    retained ζ M := by
  have eq (i : Hesse) : patch (M *ᵥ hcol ζ i) = drawPt ζ M i :=
    if_pos (hd i)
  have hit (i j : Hesse) (lt : num i < num j) :
      IsUnit ((drawPt ζ M j).1 - (drawPt ζ M i).1) := by
    rw [← eq j, ← eq i]
    exact not_not.mp (hp ⟨(i,j),lt⟩)
  have slope (i j : Hesse) (ne : i ≠ j) :
      IsUnit ((drawPt ζ M j).1 - (drawPt ζ M i).1) := by
    rcases lt_or_gt_of_ne (num_inj.ne ne) with l|l
    · exact hit i j l
    · rw [← neg_sub]
      exact (hit j i l).neg
  refine ⟨det_unit_of_basis (hd (0,0)) (hd (0,1)) (hd (1,0)) ?_,hd,slope⟩
  simp only [missedArea, eq] at ha
  exact by_contra fun h => ha ⟨slope _ _ (by decide),h⟩

end Chart

open Chart
theorem retention_sharp {R : Type*} [CommRing R] [Fintype R] {ζ : R}
    (hz : ζ^2 + ζ + 1 = 0) :
    1 - 46 * nonunitRate R ≤ prob (retained ζ) := by
  let D := fun M : Mat3 R => ∃ i : Hesse, ¬IsUnit ((M *ᵥ hcol ζ i) 2)
  let P := fun M : Mat3 R => ∃ p, missedPair ζ p M
  have db := union_prob D (fun i M => ¬IsUnit ((M *ᵥ hcol ζ i) 2))
    (fun _ h => h) (denominator_cost hz)
  have pb := union_prob P (missedPair ζ) (fun _ h => h) (pair_cost hz)
  have ab := determinant_cost hz
  have bound : prob (fun M => ¬retained ζ M) ≤ prob D + (prob P + prob (missedArea ζ)) := by
    refine le_trans ?_ ((prob_union_le D (fun M => P M ∨ missedArea ζ M)).trans
      (add_le_add le_rfl (prob_union_le P (missedArea ζ))))
    apply prob_mono
    intro M fail
    by_cases hd : D M
    · exact Or.inl hd
    by_cases hp : P M
    · exact Or.inr (.inl hp)
    refine Or.inr (.inr ?_)
    exact by_contra fun ha => fail (retained_of_pass
      (fun i => not_not.mp fun h => hd ⟨i,h⟩) (fun p h => hp ⟨p,h⟩) ha)
  rw [prob_not] at bound
  rw [pair_card] at pb
  norm_num [Hesse] at db
  norm_num at pb
  linarith only [db,pb,ab,bound]

#print axioms retention_sharp
end ConcreteF.Final
