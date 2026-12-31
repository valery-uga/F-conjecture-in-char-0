import CRTLatticeSample
import ResidualRealize

/-! # The rounding data required by the residual comparison argument -/
open scoped Classical NumberField
open NumberField MeasureTheory
open ConcreteF.TriEnergy.Residual
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {M N : ℕ}

theorem r_compact (hm : 0 < M) (hn : 0 < N) (h : Idele P)
    (D : Set (Space P)) (hd : IsCompact D) : (r hm hn h '' D).Finite := by
  obtain ⟨b,hb⟩ := hd.isBounded.exists_norm_le
  exact r_finite hm hn h b D (fun z hz => capped_of_norm (hb z hz))

theorem r_stretch (hm : 0 < M) (hn : 0 < N) (h : Idele P) {a : Ground} (ha : a ≠ 0)
    (z : Space P) :
    r hm hn h (stretch P a z) = r hm hn (h * principal P ha) z := by
  rw [r_mul,principal_apply]

theorem resc_compact (hm : 0 < M) (hn : 0 < N) (h : Idele P) {a : Ground} (ha : a ≠ 0)
    (D : Set (Space P)) (hd : IsCompact D) : (rescRound hm hn h a '' D).Finite := by
  refine ((r_compact hm hn (h * principal P ha) D hd).image (fun t => a⁻¹ * t)).subset ?_
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨_,⟨z,hz,rfl⟩,?_⟩
  rw [rescRound, r_stretch hm hn h ha]

section
variable [MeasurableSpace (Space P)]

theorem resc_finite (μ : Measure (Space P)) (hm : 0 < M) (hn : 0 < N)
    (h : Idele P) {a : Ground} (ha : a ≠ 0) (b : ℝ)
    (bound : ∀ᵐ z ∂μ, Capped z b) :
    FiniteSamples μ (rescRound hm hn h a) := by
  refine ⟨{z | Capped z b}, bound, ?_⟩
  have fin := r_finite hm hn (h * principal P ha) b {z | Capped z b} (fun _ hz => hz)
  refine (fin.image (fun t => a⁻¹*t)).subset ?_
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨_,⟨z,hz,rfl⟩,?_⟩
  rw [rescRound, r_stretch hm hn h ha]

end

def scale (P : Finset Place) [MeasurableSpace (Space P)] [BorelSpace (Space P)]
    (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M) :
    Scale (Idele P) (Space P) Ground where
  mul h x := h • x
  round := r hm hn
  measurable h := (scale_continuous h).measurable
  fibers h := (r_cells hm hn suit h).fibers
  prod a h x := by rw [mul_comm a h, r_mul]

theorem exists_profile [MeasurableSpace (Space P)] [BorelSpace (Space P)]
    (μ : Measure (Space P)) [IsProbabilityMeasure μ] (hm : 0 < M) (hn : 0 < N)
    (suit : Suitable P M) (b : ℝ) (bound : ∀ᵐ z ∂μ, Capped z b) :
    ∃ U, (scale P hm hn suit).Realizes μ U :=
  Scale.exists_profile _ (fun h => r_ae_finite μ hm hn h b bound)

#print axioms r_compact
#print axioms resc_finite
#print axioms exists_profile
end ConcreteF.CRT.Lattice
