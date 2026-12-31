import VecBasicFamily

/-!
# Nearest points in finite convex hulls

The coefficients are optimized on an ordinary compact simplex. The same
coefficients apply to every component. No completeness or definiteness
of the ambient weighted function space is required. The last step uses
the squared norm identity on a segment and an arbitrarily short step.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k] (T : Table k)
variable {I A : Type*} [Fintype I] [Fintype A]

theorem law_iff_simplex {q : A → ℝ} : IsLaw q ↔ q ∈ stdSimplex ℝ A :=
  ⟨fun h => ⟨h.nn,h.total⟩, fun h => ⟨h.1,h.2⟩⟩

theorem IsLaw.segment {p q : A → ℝ} (hp : IsLaw p) (hq : IsLaw q) {t : ℝ}
    (lo : 0 ≤ t) (hi : t ≤ 1) : IsLaw ((1-t) • p + t • q) := by
  apply law_iff_simplex.mpr
  exact convex_stdSimplex ℝ A (law_iff_simplex.mp hp) (law_iff_simplex.mp hq)
    (sub_nonneg.mpr hi) lo (sub_add_cancel _ _)

omit [Fintype I] in
theorem familyMix_linear (p q : A → ℝ) (r s : ℝ) (V : A → I → T.Point → ℝ) :
    familyMix T (r • p + s • q) V = r • familyMix T p V + s • familyMix T q V :=
  funext (fun i => mix_linear T p q r s (fun a => V a i))

theorem continuous_familySq_mix (w : I → ℝ) (V : A → I → T.Point → ℝ)
    (hV : ∀ a i, FiniteVec T (V a i)) :
    Continuous (fun q => familySq T w (familyMix T q V)) := by
  have expansion (q : A → ℝ) :
      familySq T w (familyMix T q V) =
        wgt q (fun a => wgt q (fun b => familyPair T w (V a) (V b))) := by
    rw [← familyPair_self, familyPair_mix_left T w q hV]
    exact wgt_congr q (fun a => familyPair_mix_right T w (V a) q hV)
  simp_rw [expansion]
  unfold wgt
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul
    (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const)

theorem familySq_segment (w : I → ℝ) {f g : I → T.Point → ℝ}
    (hf : ∀ i, FiniteVec T (f i)) (hg : ∀ i, FiniteVec T (g i)) (t : ℝ) :
    familySq T w ((1-t) • f + t • g) =
      (1-t) * familySq T w f + t * familySq T w g - t * (1-t) * familySq T w (g-f) := by
  have hf' : ∀ i, FiniteVec T (((1-t) • f) i) := fun i => (hf i).smul _
  have hg' : ∀ i, FiniteVec T ((t • g) i) := fun i => (hg i).smul _
  rw [familySq_add T w hf' hg', familySq_smul, familySq_smul,
      familyPair_smul_left, familyPair_smul_right, familySq_sub T w hg hf, familyPair_comm T w g f]
  ring

/-- A one-variable proof of the nearest-point inequality. -/
theorem segment_bound {a b d : ℝ} (hd : 0 ≤ d)
    (m : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      a ≤ (1-t)*a + t*b - t*(1-t)*d) :
    d ≤ b-a := by
  by_contra! h
  let ε := d - (b-a)
  have he : 0 < ε := sub_pos.mpr h
  let t := ε / (1+d+ε)
  have hc : 0 < 1+d+ε := by linarith
  have ht : 0 < t := div_pos he hc
  have hi : t ≤ 1 := (div_le_one hc).mpr (by linarith)
  have hs : t * d < ε := by
    have r : t * (1+d+ε) = ε := div_mul_cancel₀ _ hc.ne'
    exact (mul_lt_mul_of_pos_left (by linarith : d < 1+d+ε) ht).trans_eq r
  have key := mul_lt_mul_of_pos_left hs ht
  unfold ε at key
  linarith only [m t ht.le hi, key]

theorem exists_minimizer [Nonempty A] (w : I → ℝ) (V : A → I → T.Point → ℝ)
    (hV : ∀ a i, FiniteVec T (V a i)) :
    ∃ q : A → ℝ, IsLaw q ∧ ∀ p : A → ℝ, IsLaw p →
      familySq T w (familyMix T q V) ≤ familySq T w (familyMix T p V) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have ne : (stdSimplex ℝ A).Nonempty := by
    refine ⟨fun i => if i = a then 1 else 0, fun i => ?_, ?_⟩
    · by_cases e : i = a <;> simp [e]
    · simp
  obtain ⟨q,hq,m⟩ := (isCompact_stdSimplex ℝ A).exists_isMinOn ne
    (continuous_familySq_mix T w V hV).continuousOn
  exact ⟨q,law_iff_simplex.mpr hq,fun _ hp => m (law_iff_simplex.mp hp)⟩

/-- A single minimizing probability vector for the given finite family.
This applies to translations in which each coordinate has its own action. -/
theorem family_minimum [Nonempty A] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (V : A → I → T.Point → ℝ) (hV : ∀ a i, FiniteVec T (V a i)) :
    ∃ q : A → ℝ, IsLaw q ∧ ∀ p : A → ℝ, IsLaw p →
      familySq T w (familyMix T p V - familyMix T q V) ≤
        familySq T w (familyMix T p V) - familySq T w (familyMix T q V) := by
  obtain ⟨q,hq,m⟩ := exists_minimizer T w V hV
  refine ⟨q,hq,fun p hp => ?_⟩
  apply segment_bound (familySq_nonneg T w hw _)
  intro t ht hi
  have e := m _ (hq.segment hp ht hi)
  rwa [familyMix_linear, familySq_segment T w
    (finiteVec_familyMix T q hV) (finiteVec_familyMix T p hV)] at e

theorem vector_minimum [Nonempty A] (V : A → T.Point → ℝ) (hv : ∀ a, FiniteVec T (V a)) :
    ∃ q : A → ℝ, IsLaw q ∧ ∀ p : A → ℝ, IsLaw p →
      sqNorm T (mix T p V - mix T q V) ≤ sqNorm T (mix T p V) - sqNorm T (mix T q V) := by
  obtain ⟨q,hq,m⟩ := family_minimum T (fun _ : Unit => 1) (fun _ => zero_le_one)
    (fun a _ => V a) (fun a _ => hv a)
  refine ⟨q,hq,fun p hp => ?_⟩
  simpa [familySq, familyMix, wgt] using m p hp

#print axioms family_minimum
#print axioms vector_minimum
end ConcreteF.TriEnergy
