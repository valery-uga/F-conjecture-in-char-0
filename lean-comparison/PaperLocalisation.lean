import PaperUpper
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical RealInnerProductSpace Function
noncomputable section
namespace RationalSections.Localization
open NumberField IsDedekindDomain LabelHeight Motion Compactness
open Blocks Disc Residues Rooted IntegralHesse
attribute [local instance] groundNorm field_countable places_countable completed_nondiscrete
    completed_proper Universe.finite completionSigma completionBorel
variable {F : Type*} [Field F] [NumberField F]

namespace PaperLocal

/-- The finite places, with the same measurable disjoint pieces used in
    the finite lower bound. -/
abbrev AtPrime (U : Universe F) (v : primePlaces F) :=
  Readout U (piece U placeMap v.val) (placeMap v.val)

theorem available (U : Universe F) (v : primePlaces F) : Nonempty (AtPrime U v) := by
  have t := direct_arithmetic U
  obtain ⟨g,u,c⟩ := side_and_line U placeMap t.lower
  have d := weak_approximation F
  let a := archPlace F
  have b := from_base U placeMap (based_on_sides U placeMap d a g c u)
  have p := earlier_inputs U placeMap d a b (pencil_regular U placeMap g)
    (test_on_triangle U placeMap t.second)
  exact ⟨(lemma_on_piece U placeMap d a p (side_input U placeMap d a b p) v.val).choose⟩

theorem prime_dense (F : Type*) [Field F] [NumberField F] :
    DenseRange fun x => fun i : primePlaces F => placeMap i.val x := by
  let r := fun x : ∀ i : AllPlaces F, completedField i => fun i : primePlaces F => x i.val
  have s : Function.Surjective r := by
    intro y
    refine ⟨fun i => if h : i ∈ primePlaces F then y ⟨i,h⟩ else 0,?_⟩
    funext i
    exact dif_pos i.property
  exact s.denseRange.comp (weak_approximation F) (continuous_pi fun i => continuous_apply i.val)

variable (U : Universe F) (R : ∀ v : primePlaces F, RingLaw (completedField v.val))

def expected (z : F) (v : primePlaces F) (G : AtPrime U v) : ℝ :=
  let C := integral_model (placeMap v.val z)
  ∫ a, local_mass G (project C a) ∂draw (R v) C

theorem nonnegative (z : F) (v : primePlaces F) (G : AtPrime U v) :
    0 ≤ expected U R z v G :=
  integral_nonneg fun _ => measureReal_nonneg

/-- The finite estimate is on actual summands of the all-place estimate.
    Extend the readout on the finite family by any of the available versions
    at the other places. The sum of nonnegative terms is in ℝ≥0∞. -/
theorem mass (arch : IsEmpty (F →+* ℝ)) {z : F} (hz : z^3 = 1) (dz : z ≠ 1)
    (ball : ∀ v t, t ∈ (R v).O ↔ ‖t‖ ≤ 1) {N : ℕ} (p : 0 < N)
    (w : ∀ v, (R v).w ≤ 1/(N:ℝ)) :
    ∃ G : ∀ v, AtPrime U v, 24 ≤ N →
      4 ≤ (∑' v, ENNReal.ofReal (expected U R z v (G v))) +
        ENNReal.ofReal (2^17 * (1 / Real.sqrt N)) := by
  let H := fun v => Classical.choice (available U v)
  have np : (0:ℝ) < N := by exact_mod_cast p
  let τ := 1 / Real.sqrt N
  have t : 0 < τ := by unfold τ; positivity
  by_cases n : 25 ≤ N
  · have l : τ ≤ 1/5 := by
      have k : (5:ℝ)^2 ≤ N := by norm_num; exact_mod_cast n
      exact one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le k)
    have e : τ^2 = 1/(N:ℝ) := by unfold τ; rw [div_pow, one_pow, Real.sq_sqrt np.le]
    obtain ⟨B,_,sub,A,_,_,_,_,lower⟩ :=
      uniform_local_bound U placeMap (weak_approximation F) (archPlace F)
        (direct_arithmetic U) (primePlaces F) (primePlaces_outside arch)
        primePlaces_ultrametric R ball hz dz (non_singleton grid_szemeredi U)
        (primePlaces_nonempty F) t l (fun v => (w v).trans e.ge)
    let incl : B → primePlaces F := fun i => ⟨i.val,sub i.property⟩
    have inj : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun v : primePlaces F => v.val) h)
    let G : ∀ v, AtPrime U v := fun v => if h : v.val ∈ B then A ⟨v.val,h⟩ else H v
    have eq (i : B) : G (incl i) = A i := dif_pos i.property
    refine ⟨G,fun _ => ?_⟩
    let m := fun v => ENNReal.ofReal (expected U R z v (G v))
    have up := ENNReal.tsum_comp_le_tsum_of_injective inj m
    rw [tsum_fintype] at up
    have m0 (i : B) : 0 ≤ expected U R z (incl i) (A i) := nonnegative U R z _ _
    change 4 ≤ (∑ i : B, expected U R z (incl i) (A i)) + 98415 * τ at lower
    have b := ENNReal.ofReal_le_ofReal lower
    rw [ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => m0 i)) (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => m0 i)] at b
    norm_num only [ENNReal.ofReal_ofNat] at b
    refine b.trans (add_le_add (le_trans (le_of_eq ?_) up) (ENNReal.ofReal_le_ofReal ?_))
    · exact Finset.sum_congr rfl fun i _ => by dsimp [m]; rw [eq]
    · exact mul_le_mul_of_nonneg_right (by norm_num) t.le
  · refine ⟨H,fun _ => ?_⟩
    have bd : (N:ℝ) ≤ 5^2 := by norm_num; exact_mod_cast (Nat.le_of_lt (not_le.mp n))
    have a : (1:ℝ)/5 ≤ τ :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr np) ((Real.sqrt_le_iff).mpr ⟨by norm_num,bd⟩)
    have large : (4:ℝ) ≤ 2^17 * τ := by linarith
    exact (by simpa only [ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal large : (4:ℝ≥0∞) ≤ ENNReal.ofReal (2^17 * τ)).trans
        (le_add_self)

/-- The real integral in each expectation is genuine. This bound applies
    even to matrices off the support of the placement measure. -/
theorem expected_integrable (z : F) (i : primePlaces F) (G : AtPrime U i)
    (pr : IsProbabilityMeasure (draw (R i) (integral_model (placeMap i.val z)))) :
    let C := integral_model (placeMap i.val z)
    Integrable (fun a => local_mass G (project C a)) (draw (R i) C) := by
  intro C
  have den := dense_at placeMap (weak_approximation F) i.val
  have dense : DenseRange (fun a => fun _ : Unit => placeMap i.val a) := by
    have sur : Function.Surjective (fun x : completedField i.val => fun _ : Unit => x) :=
      fun u => ⟨u (),funext (fun _ => rfl)⟩
    exact sur.denseRange.comp den (continuous_pi fun _ => continuous_id)
  have dj : Pairwise (Disjoint on fun _ : Unit => piece U placeMap i.val) :=
    fun _ _ ne => (ne (Subsingleton.elim _ _)).elim
  refine Integrable.of_bound (local_mass_measurable G
    (project_meas C)).aestronglyMeasurable ((Fintype.card Hesse:ℝ)^2) ?_
  filter_upwards with a
  rw [Real.norm_of_nonneg (show 0 ≤ local_mass _ _ from measureReal_nonneg)]
  have total := (lists (fun _ : Unit => placeMap i.val) dense
    (fun _ => piece_measurable U placeMap i.val) dj (fun _ => G) (fun _ => project C a)).1
  simp only [cost_lists,Fintype.sum_unique] at total
  apply ENNReal.toReal_le_of_le_ofReal (sq_nonneg _)
  apply le_trans _ total
  exact measure_mono (fun x hx => ⟨odd_uses hx.1,odd_uses hx.2.1,odd_uses hx.2.2⟩)

/-- The local theorem for any lower bound N for all residue cardinalities,
    in particular their minimum. Readout includes joint measurability and
    agreement, RulesAt the local forbidden events, and ListRules all three
    counting bounds. The last inequality is conditional only on 24 ≤ N. -/
theorem localisation (arch : IsEmpty (F →+* ℝ)) {z : F} (hz : z^3 = 1) (dz : z ≠ 1)
    {N : ℕ} (p : 0 < N)
    (res : ∀ P : Ideal (𝓞 F), P.IsMaximal → N ≤ Nat.card (𝓞 F ⧸ P)) :
    (∀ v : primePlaces F, MeasurableSet (piece U placeMap v.val)) ∧
    Pairwise (Disjoint on fun v : primePlaces F => piece U placeMap v.val) ∧
    ∃ R : ∀ v : primePlaces F, RingLaw (completedField v.val),
      (∀ v t, t ∈ (R v).O ↔ ‖t‖ ≤ 1) ∧ (∀ v, (R v).w ≤ 1/(N:ℝ)) ∧
    ∃ G : ∀ v, AtPrime U v,
      (∀ v, RulesAt (R v) (G v)) ∧
      (∀ B : Finset (primePlaces F),
        ListRules (fun v : B => placeMap v.val.val) (fun v => G v.val)) ∧
      (24 ≤ N → (∀ v, IsProbabilityMeasure
          (draw (R v) (integral_model (placeMap v.val z)))) ∧
        (∀ v, let C := integral_model (placeMap v.val z)
              Integrable (fun a => local_mass (G v) (project C a)) (draw (R v) C)) ∧
        4 ≤ (∑' v, ENNReal.ofReal (expected U R z v (G v))) +
          ENNReal.ofReal (2^17 * (1 / Real.sqrt N))) := by
  have dj : Pairwise (Disjoint on fun v : primePlaces F => piece U placeMap v.val) :=
    fun _ _ h => pieces_disjoint U placeMap (Subtype.val_injective.ne h)
  obtain ⟨D,ball,w⟩ := primePlaces_ring_laws F p res
  obtain ⟨G,h⟩ := mass U D arch hz dz ball p w
  refine ⟨fun v => piece_measurable U placeMap v.val,dj,D,ball,w,G,
    fun v => rules_at (D v) (G v) (dense_at placeMap (weak_approximation F) v.val),?_,?_⟩
  · intro B
    exact list_rules (fun v : B => placeMap v.val.val)
      (restrict_dense (fun v : primePlaces F => placeMap v.val) (prime_dense F) B)
      (fun v => piece_measurable U placeMap v.val.val)
      (fun _ _ d => dj (Subtype.val_injective.ne d)) (fun v => G v.val)
  · intro n
    have prob (v : primePlaces F) : IsProbabilityMeasure
        (draw (D v) (integral_model (placeMap v.val z))) := by
      have root : (placeMap v.val z)^3 = 1 := by rw [← map_pow,hz,map_one]
      have ne : placeMap v.val z ≠ 1 := by
        rw [← map_one (placeMap v.val)]
        exact (placeMap v.val).injective.ne dz
      exact draw_prob (D v) _ (col_primitive root ne (D v) (ball v))
        ((w v).trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast n)))
    exact ⟨prob,fun v => expected_integrable U D z v (G v) (prob v),h n⟩

include U in
/-- Use the very same readouts in Theorem 4.2 and Proposition 4.8. -/
theorem combined (arch : IsEmpty (F →+* ℝ)) {z : F} (hz : z^3 = 1) (dz : z ≠ 1)
    {N : ℕ} (n : 24 ≤ N)
    (res : ∀ P : Ideal (𝓞 F), P.IsMaximal → N ≤ Nat.card (𝓞 F ⧸ P))
    {δ : ℝ} (p : 0 < δ) (l : δ ≤ 1/12) (small : 2^16 * (1/(N:ℝ)) ≤ δ^40) :
    (4:ℝ) ≤ 3024 * 290 * δ + 2^17 * (1 / Real.sqrt N) := by
  obtain ⟨ms,dj,D,ball,w,G,_,_,mass'⟩ := localisation U arch hz dz (by omega : 0 < N) res
  have low := (mass' n).2.2
  have up : Summable (fun v => expected U D z v (G v)) ∧
      ∑' v, expected U D z v (G v) ≤ 3024 * 290 * δ :=
    paper_upper D (fun v => placeMap v.val) G
      (restrict_dense (fun v : primePlaces F => placeMap v.val) (prime_dense F))
      (fun i => dense_at placeMap (weak_approximation F) i.val)
      ms dj ball hz dz p l
      (fun v => (w v).trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast n)))
      (fun v => (mul_le_mul_of_nonneg_left (w v) (by norm_num : (0:ℝ) ≤ 2^16)).trans small)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun v => nonnegative U D z v (G v)) up.1] at low
  have b := low.trans (add_le_add_left (ENNReal.ofReal_le_ofReal up.2) _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at b
  have c := ENNReal.toReal_mono ENNReal.ofReal_ne_top b
  rw [ENNReal.toReal_ofReal (by positivity)] at c
  simpa using c

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 3072 in
include U in
/-- The contradiction with the exact two constants used by the paper. -/
theorem contradiction (arch : IsEmpty (F →+* ℝ)) {z : F} (hz : z^3 = 1) (dz : z ≠ 1)
    (res : ∀ P : Ideal (𝓞 F), P.IsMaximal → 2^816 ≤ Nat.card (𝓞 F ⧸ P)) : False := by
  have h := combined U arch hz dz (by norm_num : 24 ≤ (2:ℕ)^816) res
    (by norm_num : (0:ℝ) < 1/2^20) (by norm_num) (by norm_num)
  have r : Real.sqrt (↑((2:ℕ)^816) : ℝ) = 2^408 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    norm_num
  rw [r] at h
  norm_num at h

#print axioms mass
#print axioms localisation
#print axioms combined
#print axioms contradiction
end PaperLocal
end RationalSections.Localization
