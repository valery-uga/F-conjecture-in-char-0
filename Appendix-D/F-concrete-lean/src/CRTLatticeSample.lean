import CRTLatticeCovariant

/-!
# Finite support of transformed lattice samples

Each transformed sample is evaluated on an actual point of the product.
A bound on the coordinates of the point and the idele, on the cell
parameters, and on the residue sizes gives a uniform expression bound.
-/
open scoped Classical NumberField
open NumberField MeasureTheory ExplicitCurve
open ConcreteF.TriEnergy.Residual
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {M N t : ℕ}

/-- A coordinatewise bound in the original completions. -/
def Capped (z : Space P) (b : ℝ) : Prop :=
  (∀ v, ‖z.1 v‖ ≤ b) ∧ (∀ v, ‖z.2 v‖ ≤ b)

theorem Capped.mono {z : Space P} {b c : ℝ} (hz : Capped z b) (h : b ≤ c) :
    Capped z c := ⟨fun v => (hz.1 v).trans h,fun v => (hz.2 v).trans h⟩

theorem capped_of_norm {z : Space P} {b : ℝ} (h : ‖z‖ ≤ b) : Capped z b :=
  ⟨fun v => (norm_le_pi_norm z.1 v).trans ((norm_fst_le z).trans h),
   fun v => (norm_le_pi_norm z.2 v).trans ((norm_snd_le z).trans h)⟩

theorem Capped.smul {z : Space P} {h : Idele P} {b : ℝ} (hz : Capped z b)
    (hh : Capped h.val b) (hb : 0 ≤ b) : Capped (h • z) (b*b) := by
  constructor
  · intro v
    change ‖h.val.1 v * z.1 v‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hh.1 v) (hz.1 v) (norm_nonneg _) hb
  · intro v
    change ‖h.val.2 v * z.2 v‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hh.2 v) (hz.2 v) (norm_nonneg _) hb

theorem sq_le_E (ht : primeP ≤ t) : t*t ≤ E t :=
  ((Within.start (primeP_prime.two_le.trans ht) (Nat.le_refl t)).mul
    (Within.start (primeP_prime.two_le.trans ht) (Nat.le_refl t))).pay
      (primeP_prime.one_lt.le.trans ht)

theorem r_short (ht : primeP ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (hm : 0 < M) (hn : 0 < N) (m : M ≤ t) (n : N ≤ t)
    (h : Idele P) (hh : Capped h.val t) (z : Space P) (hz : Capped z t) :
    RatFunc.C (r hm hn h z) ∈ opSet omegaK (E (E (E t))) := by
  have less : (t:ℝ)*t ≤ (E t:ℝ) := by exact_mod_cast sq_le_E ht
  have b := (hz.smul hh (Nat.cast_nonneg _)).mono less
  exact fullRound_short (ht.trans (E.grows t)) (fun v hv => (cap v hv).trans (E.grows t))
    hm hn (m.trans (E.grows t)) (n.trans (E.grows t)) (h • z) b.1 b.2

/-- A scalar formula for the seed controlling a bounded set D and a fixed idele. -/
def sampleSeed (P : Finset Place) (M N : ℕ) (h : Idele P) (b : ℝ) : ℕ :=
  primeP + P.sup (fun v => Ideal.absNorm v.asIdeal) + M + N + ⌈‖h.val‖⌉₊ + ⌈b⌉₊

theorem r_support_bound (hm : 0 < M) (hn : 0 < N) (h : Idele P) (b : ℝ)
    (z : Space P) (hz : Capped z b) :
    RatFunc.C (r hm hn h z) ∈ opSet omegaK (E (E (E (sampleSeed P M N h b)))) := by
  let u := sampleSeed P M N h b
  have cap (v) (hv : v ∈ P) : Ideal.absNorm v.asIdeal ≤ u := by
    have low := Finset.le_sup (f := fun v : Place => Ideal.absNorm v.asIdeal) hv
    unfold u sampleSeed
    omega
  have le (y : ℝ) (c : ⌈y⌉₊ ≤ u) : y ≤ (u:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr c)
  exact r_short (by unfold u sampleSeed; omega) cap hm hn
    (by unfold u sampleSeed; omega) (by unfold u sampleSeed; omega)
    h (capped_of_norm (le _ (by unfold u sampleSeed; omega))) z
    (hz.mono (le _ (by unfold u sampleSeed; omega)))

theorem r_finite (hm : 0 < M) (hn : 0 < N) (h : Idele P) (b : ℝ)
    (D : Set (Space P)) (bound : ∀ z ∈ D, Capped z b) :
    (r hm hn h '' D).Finite :=
  short_finite (fun z hz => r_support_bound hm hn h b z (bound z hz))

section
variable [MeasurableSpace (Space P)] (μ : Measure (Space P))

theorem r_ae_finite (hm : 0 < M) (hn : 0 < N) (h : Idele P) (b : ℝ)
    (bound : ∀ᵐ z ∂μ, Capped z b) :
    ∃ D : Set (Space P), (∀ᵐ z ∂μ, z ∈ D) ∧ (r hm hn h '' D).Finite :=
  ⟨{z | Capped z b},bound,r_finite hm hn h b _ (fun _ hz => hz)⟩

end
#print axioms r_support_bound
#print axioms r_ae_finite
end ConcreteF.CRT.Lattice
