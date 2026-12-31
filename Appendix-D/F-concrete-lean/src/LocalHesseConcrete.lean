import LocalHesseChart
import LocalHesseRadius
import MarksBounds
import Family

/-!
# The fixed polynomial family really contains the displayed Hesse configuration

The slope and intercept use the powers 0 and p of the primitive root.
The entries of the corresponding matrices have absolute value at most 12.
Consequently every proposed F-decomposition of the exact family of (1.1)
has an odd event of weight four on these nine labels.
-/

open Set MeasureTheory
open scoped Classical Polynomial ENNReal
open RationalSections.Rooted RationalSections.LabelHeight
open RationalSections.Configuration (powerBox)
noncomputable section
namespace ConcreteF.Nine

section
variable {K : Type*} [Field K] {D m p : ℕ}

private theorem two_terms (w : K) (hp : 0 < p) (hd : p < D)
    (a : ℤ × ℤ) (ha : a.1.natAbs ≤ m) (hb : a.2.natAbs ≤ m) :
    ∃ c : Fin D → ℤ, (∀ i, (c i).natAbs ≤ m) ∧
       atRoot (w^p) a = ∑ i, (c i : K) * w ^ i.val := by
  let i₀ : Fin D := ⟨0, hp.trans hd⟩
  let i₁ : Fin D := ⟨p, hd⟩
  have ne : i₀ ≠ i₁ := fun he => hp.ne (congrArg Fin.val he)
  let c (i : Fin D) := (if i = i₀ then a.1 else 0) + (if i = i₁ then a.2 else 0)
  refine ⟨c, ?_, ?_⟩
  · intro i
    by_cases h : i = i₀
    · subst i
      simpa [c,ne] using ha
    by_cases h' : i = i₁
    · simpa [c,h',ne.symm] using hb
    simp [c,h,h']
  · simp only [c,Int.cast_add,apply_ite (Int.cast (R := K)),Int.cast_zero,add_mul,
      ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      if_true, i₀, i₁, pow_zero, mul_one, atRoot]

/-- Every one of the nine is already a mark for any radius ≥ 12. -/
theorem labels_mem (w : K) (hp : 0 < p) (hd : p < D) (hm : 12 ≤ m)
    (i : Hesse) : labels (w^p) i ∈ powerBox w D m := by
  apply coeffBound_iff.mp
  obtain ⟨a,b,c,d⟩ := coefficient_bound i
  constructor
  · unfold affine
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_C_mul_le _ _).trans
      rw [Polynomial.natDegree_X]
      omega
    rw [Polynomial.natDegree_C]
    omega
  intro j
  simp only [affine,Polynomial.coeff_add,Polynomial.coeff_C_mul_X,Polynomial.coeff_C]
  by_cases h : j.val = 0
  · simp only [h, zero_ne_one, ↓reduceIte, zero_add]
    exact two_terms w hp hd _ (c.trans hm) (d.trans hm)
  by_cases h' : j.val = 1
  · simp only [h', one_ne_zero, ↓reduceIte, add_zero]
    exact two_terms w hp hd _ (a.trans hm) (b.trans hm)
  simp only [h,h',↓reduceIte,zero_add]
  exact ⟨fun _ => 0, by simp, by simp⟩

end

def zeta : Ground := omegaK ^ primeP

theorem zeta_primitive : IsPrimitiveRoot zeta 3 :=
  IsPrimitiveRoot.pow (Nat.mul_pos (by decide : 0 < 3) primeP_prime.pos)
    omegaK_primitive (Nat.mul_comm 3 primeP)

theorem dimD_gt_p : primeP < dimD := by
  have hp := (show 2 < 2^816 by decide +kernel).trans primeP_large
  unfold dimD
  omega

theorem fixed_mem (i : Hesse) : labels zeta i ∈ fixedLabels :=
  labels_mem omegaK primeP_prime.pos dimD_gt_p radius_ge_12 i

theorem fixed_odd_mass {μ : Mass Ground} [IsFiniteMeasure μ] (h : CorrectOn μ fixedLabels) :
    μ {x | oddColors (labels zeta) x} = 4 ∧
    ∀ᵐ x ∂μ, oddColors (labels zeta) x → ∃ c : Swatch Hesse,
      x ∈ cylinderSet (labels zeta) c ∧ conclusion twelve (block c) := by
  have hz := zeta_primitive.pow_eq_one
  have ne := zeta_primitive.ne_one (by decide)
  exact ConcreteF.nine h zeta hz ne (slope zeta) (intercept zeta)
    (chart_eq hz ne) (slope_inj hz ne) fixed_mem

/-- A hypothesis on the exact finite family forces the simultaneous height
identities and the Hesse conclusion for one explicit set of its sections. -/
theorem fixed_decomposition (hd : decomposed fixedLabels) :
    ∃ μ : Mass Ground, IsFiniteMeasure μ ∧ CorrectOn μ fixedLabels ∧
      μ {x | oddColors (labels zeta) x} = 4 ∧
      ∀ᵐ x ∂μ, oddColors (labels zeta) x → ∃ c : Swatch Hesse,
        x ∈ cylinderSet (labels zeta) c ∧ conclusion twelve (block c) := by
  obtain ⟨μ, finite, correct⟩ := mass_of_decomposed hd
  exact ⟨μ, finite, correct, fixed_odd_mass correct⟩

#print axioms fixed_mem
#print axioms fixed_odd_mass
#print axioms fixed_decomposition
end ConcreteF.Nine
