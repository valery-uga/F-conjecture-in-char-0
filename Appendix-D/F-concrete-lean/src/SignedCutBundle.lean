import SignedCutSize
import SignedCutFromPair

/-!
# From the signed pair output to witnesses in the given number field

The required dilation lists are specified for every subset, with
singletons included. Both the translation lists for the final motions
and the finite disjoint-place tests occur among the bounded lists.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed

variable {T : Table Ground} {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {S U : Places} {b g : T.Point → ℝ} {c : ↥S → T.Point → ℝ}
  {t τ u δ η η₀ r ξ : ℝ} {F : T.Active → Prop} {d : ℕ}

theorem mem_alone {I : Type*} (i j : I) : alone j i = true ↔ i = j := by simp [alone]

theorem restrict_alone (j : ↥S) : restrictPlaces (alone j) = {j.val} := by
  ext v
  rw [restrictPlaces_mem, Finset.mem_singleton]
  constructor
  · rintro ⟨h,e⟩
    exact congrArg Subtype.val ((mem_alone _ _).mp e)
  · rintro rfl
    exact ⟨j.property,(mem_alone _ _).mpr rfl⟩

theorem normal_ground
    (motion : PairMotion T c r (groups D U S t d)) (hr : 0 ≤ r) (small : 8*r ≤ ξ) :
    Normalized T c ξ (singles D U S t d) (groups D U S t d) := by
  have eq : singles D U S t d = fun j => groups D U S t d (alone j) := by
    funext j
    rw [singles, groups, restrict_alone]
  rw [eq]
  exact normal_of_pair T motion hr small

theorem input_bridge (side : PairOutput T b c r)
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η₀) (hη : 0 < η)
    (pr : r ≤ (workPrecision τ δ η₀ η)^2/4096) :
    Input T b g c (workPrecision τ δ η₀ η) ∧ 8*r ≤ workPrecision τ δ η₀ η := by
  have hu : 0 < cutError τ δ η₀ :=
    separationError_pos (level_bounds ht ht1 hd hd1).1 (by positivity) he
  obtain ⟨_,_,_,px,_,x1⟩ := cut_rates ht ht1 hd hd1 hu hη
  change 0 < workPrecision τ δ η₀ η at px
  change workPrecision τ δ η₀ η ≤ 1/10 at x1
  refine ⟨input_of_pair T side fg ng bg px.le pr,?_⟩
  linarith only [px,pr,mul_le_mul_of_nonneg_left x1 px.le]

def chosenLayers (x a : ℕ) (pa : 0 < a) (U S : Places) (τ δ η₀ η : ℝ) :=
  layersAt x a pa U S (workError τ δ η₀ η)

def preDrift (act : Ground → Posn Ground) (x a : ℕ) (pa : 0 < a) (U S : Places)
    (τ δ η₀ η : ℝ) :=
  (chosenLayers x a pa U S τ δ η₀ η).support act 0

set_option maxHeartbeats 750000 in
/-- Every scale in this implication has been specified by a formula or an
input bound. The error target r precedes the arithmetic choice of S. -/
theorem pair_select {x a : ℕ} (hx : 10^6 ≤ x) (hp : primeP ≤ x)
    (hs : S.card ≤ x) (ha : 0 < a) (ax : a ≤ x) (sub : S ⊆ U)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ U → Ideal.absNorm v.asIdeal ≤ P x)
    (pt : (a:ℝ)⁻¹ ≤ t)
    (scale : Scales act D)
    (ht : (x:ℝ)⁻¹ ≤ τ) (ht1 : τ ≤ 1) (hd : (x:ℝ)⁻¹ ≤ δ) (hd1 : δ ≤ 1)
    (he : (x:ℝ)⁻¹ ≤ η₀) (hη : (x:ℝ)⁻¹ ≤ η)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK x)
    (ex : TranslationExclusion T F (Z.image act)
      ((δ/10^6/4)*(separationLevel (level τ δ) (δ/10^6))^2) η₀)
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (preDrift act x a ha U S τ δ η₀ η) (2*workError τ δ η₀ η))
    (hr : 0 ≤ r) (pr : r ≤ (workPrecision τ δ η₀ η)^2/4096)
    (side : PairOutput T b c r)
    (motion : PairMotion T c r (groups D U S t (selectionDepth (E x)))) :
    let L := chosenLayers x a ha U S τ δ η₀ η
    ∃ j < L.steps, ∃ q : ↥(L.products act j) → ℝ, IsLaw q ∧
      Result T F b g (fun i => |avgShift T q Subtype.val (c i)|)
        (singleTests act D L S t (splitDepth (E x)) (selectionDepth (E x)) j)
          τ (level τ δ) δ η := by
  have pos : 0 < (x:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (ha.trans_le ax))
  obtain ⟨inp,dr⟩ := input_bridge side fg ng bg (pos.trans_le ht) ht1
    (pos.trans_le hd) hd1 (pos.trans_le he) (pos.trans_le hη) pr
  obtain ⟨adeq,hn,_⟩ := layers_ready hx hp hs ha ax sub cap pt ht hd he hη
  have hz' (z) (hz0 : z ∈ Z) := opSet_mono omegaK (E.grows x) (hz z hz0)
  exact selected_ground adeq scale (pos.trans_le ht) ht1 (pos.trans_le hd) hd1
    (pos.trans_le he) (pos.trans_le hη) hz' hn ex inp (normal_ground motion hr dr) dg

#print axioms pair_select
end ConcreteF.TriEnergy.Signed
