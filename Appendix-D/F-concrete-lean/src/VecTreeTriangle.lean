import VecTree

/-!
# Simultaneous coverage by the side averages

A single choice of an offer and averaging coefficients controls every
subevent. The only subevent used in the last inequality is the part of
the given triangle on which all selected coordinates are small. This
use is legitimate because the lists and the common averaging law have
already been fixed. The successful arithmetic law may depend on this
subevent.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k : Type*} [Field k] {G I J N Q : Type*} [Group G] [Fintype I]

theorem indicator_nonnegative (T : Table k) (A : T.Active → Prop) :
    0 ≤ indicator T A := fun _ => flag_nn _

theorem indicator_mono (T : Table k) {A W : T.Active → Prop}
    (le : ∀ i, A i → W i) : indicator T A ≤ indicator T W := by
  intro i
  apply flag_mono
  rintro ⟨g,h⟩
  exact ⟨g,le _ h⟩

theorem indicator_norm (T : Table k) {w : I → ℝ} (hw : IsLaw w) (W : T.Active → Prop) :
    familySq T w (fun _ => indicator T W) = mass T.wt W :=
  (hw.const _).trans (sqNorm_indicator T W)

theorem indicator_estimate (T : Table k) {b : T.Point → ℝ} (hb : FiniteVec T b)
    {A : T.Active → Prop} {τ : ℝ}
    (small : ∀ r, A r → b (row T T.core r) ≤ τ) :
    pair T b (indicator T A) ≤ τ * mass T.wt A := by
  have h := finiteVec_indicator T A
  rw [← sqNorm_indicator, ← pair_self, ← pair_smul_left]
  refine Summable.tsum_le_tsum ?_ (hb.pair_summable _) ((h.smul τ).pair_summable _)
  intro z
  by_cases ex : ∃ s : z.1 ∈ T.core, A (⟨z.1,s⟩,z.2)
  · have eq : indicator T A z = 1 := flag_true ex
    simp only [Pi.smul_apply,smul_eq_mul,eq,mul_one]
    obtain ⟨s,hs⟩ := ex
    exact mul_le_mul_of_nonneg_left (small (⟨z.1,s⟩,z.2) hs) (vol_nn T z)
  simp only [show indicator T A z = 0 from flag_false ex,mul_zero,le_refl]

theorem subevent_upper (T : Table k) {w : I → ℝ} (hw : IsLaw w)
    {W : T.Active → Prop} (size : mass T.wt W = 1)
    {b : Vectors T I} (hb : ∀ i, FiniteVec T (b i)) {τ : ℝ} (ht : 0 ≤ τ)
    {A : T.Active → Prop} (le : ∀ r, A r → W r)
    (small : ∀ r, A r → ∀ i, b i (row T T.core r) ≤ τ) :
    familyPair T w b (fun _ => indicator T A) ≤ τ := by
  have m := (mass_mono T.wt_nn le).trans_eq size
  apply hw.le
  intro i
  exact (indicator_estimate T (hb i) (A := A) (τ := τ)
    (fun r hr => small r hr i)).trans (mul_le_of_le_one_right ht m)

theorem coverage_arithmetic {α d t s : ℝ} (ha : 0 < α)
    (small : t ≤ (α^3/2^16)/1024) (hd : 0 ≤ d) (h3 : d ≤ 3)
    (hs : s ≤ (α^3/2^16)/4) :
    d * (s + 64*t) < α^3/2^16 := by
  have p : 0 < α^3/2^16 := by positivity
  have k : s + 64*t ≤ (α^3/2^16)*(5/16) := by linarith only [small,hs]
  refine (mul_le_mul_of_nonneg_left k hd).trans_lt ?_
  refine (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (α^3/2^16)*(5/16))).trans_lt ?_
  linarith only [p]

theorem Minima.covers {T : Table k} {D : I → G →* Posn k} {w : I → ℝ}
    {α t d : ℝ} {W : T.Active → Prop} {o : Offer G J}
    (a : Minima T D w (fun _ => indicator T W) o t)
    (hw : IsLaw w) (ha : 0 < α) (ht : 0 < t) (small : t ≤ (α^3/2^16)/1024)
    (hd : 0 ≤ d) (h3 : d ≤ 3) (size : mass T.wt W = 1)
    (E : Q → Vectors T I → ℝ) (arith : Arithmetic T D w o t d E)
    (lower : ∀ q (A : T.Active → Prop), (∀ i, A i → W i) →
      α ≤ mass T.wt A → α^3/2^16 ≤ E q (fun _ => indicator T A)) :
    mass T.wt (fun r => W r ∧ ∀ i, a.b i (row T T.core r) < (α^3/2^16)/4) < α := by
  let A := fun r => W r ∧ ∀ i, a.b i (row T T.core r) < (α^3/2^16)/4
  have sub : ∀ i, A i → W i := fun _ h => h.1
  have hf : ∀ _ : I, FiniteVec T (indicator T W) := fun _ => finiteVec_indicator T W
  have unit := (indicator_norm T hw W).trans size
  obtain ⟨q,hq⟩ := a.positive hw.nn hf unit.le ht hd arith
    (h := fun _ => indicator T A)
    (fun _ => indicator_nonnegative T A) (fun _ => indicator_mono T sub)
  have upper := subevent_upper T hw size (a.b_finite hf)
    (show 0 ≤ (α^3/2^16)/4 by positivity) sub (fun r hr i => (hr.2 i).le)
  apply lt_of_not_ge
  intro m
  exact (coverage_arithmetic ha small hd h3 upper).not_ge ((lower q A sub m).trans hq)

theorem triangle_cover (T : Table k) (D : I → G →* Posn k)
    {w : I → ℝ} (hw : IsLaw w) {α t d : ℝ} (ha : 0 < α) (ht : 0 < t)
    (small : t ≤ (α^3/2^16)/1024) (hd : 0 ≤ d) (h3 : d ≤ 3)
    (W : T.Active → Prop) (size : mass T.wt W = 1)
    (offers : N → Offer G J) {L : Finset G} (tree : Reaches offers (levels t) L)
    (E : Q → Vectors T I → ℝ) (arith : ∀ n, Arithmetic T D w (offers n) t d E)
    (lower : ∀ q (A : T.Active → Prop), (∀ i, A i → W i) →
      α ≤ mass T.wt A → α^3/2^16 ≤ E q (fun _ => indicator T A)) :
    ∃ n, ∃ a : Minima T D w (fun _ => indicator T W) (offers n) t,
      mass T.wt (fun r => W r ∧ ∀ i, a.b i (row T T.core r) < (α^3/2^16)/4) < α := by
  have sz := (indicator_norm T hw W).trans size
  obtain ⟨n,⟨a⟩⟩ := selection D hw.nn (fun _ => finiteVec_indicator T W) sz.le ht offers tree
  exact ⟨n,a,a.covers hw ha ht small hd h3 size E (arith n) lower⟩

#print axioms indicator_estimate
#print axioms Minima.covers
#print axioms triangle_cover
end ConcreteF.TriEnergy.Tree
