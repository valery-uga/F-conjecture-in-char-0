import SignedCutCommon

/-!
# The common selection on an actual finite list of places

The primal input is the exclusion of large invariant translations on the
named event. Separating every two complementary sets of places is derived
from this input by the explicit weak approximation and finite averaging
constructions. The output family consists of the averaged signed vectors.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed

def splitDepth (x : ℕ) := E (E x)
def selectionDepth (x : ℕ) := splitDepth (splitDepth x)

variable {T : Table Ground} {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {S : Places} {b g : T.Point → ℝ} {c : ↥S → T.Point → ℝ} {L : Layers}
  {x : ℕ} {t ε ξ τ u δ η η₀ : ℝ} {F : T.Active → Prop}

structure Adequate (L : Layers) (S : Places) (x : ℕ) (t ε : ℝ) : Prop where
  large : primeP ≤ x
  sub : S ⊆ L.ambient
  cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ L.ambient → Ideal.absNorm v.asIdeal ≤ P x
  price : selectionDepth x + 1 ≤ L.depth
  count : L.components = familyLen ↥S
  enough : 4 ≤ (L.steps:ℝ)*ε^2
  width : 4*(2*L.denom L.steps) ≤ x
  precision : (L.base:ℝ)⁻¹ ≤ t

theorem Adequate.req (h : Adequate L S x t ε) (scale : Scales act D)
    {j : ℕ} (hj : j < L.steps) :
    Requests (singleTests act D L S t (splitDepth x) (selectionDepth x) j)
      (cutTests act L S (splitDepth x) j) (fun _ => L.tests act j)
      (normals D L.ambient S t (selectionDepth x)) := by
  have ex : x ≤ splitDepth x := (E.grows _).trans (E.grows _)
  have upper := h.width
  have bound := L.denom_le hj.le
  have lower : L.base ≤ L.denom j := by
    simpa [Layers.denom] using L.denom_le (Nat.zero_le j)
  have wide : ((2*L.denom j : ℕ):ℝ)⁻¹ ≤ t := by
    exact (inv_anti₀ (Nat.cast_pos.mpr L.width)
      (Nat.cast_le.mpr (by omega : L.base ≤ 2*L.denom j))).trans h.precision
  exact all_requests (x := splitDepth x) scale (h.large.trans ex) le_rfl h.sub
    (fun v hv => (h.cap v hv).trans (P.mono ex)) h.price (by omega) wide

theorem Adequate.separates (h : Adequate L S x t ε) (scale : Scales act D)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK x)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η₀)
    (hn : Tree.levels (separationError (level τ δ) (δ/10^6) η₀/2) ≤ x)
    (ex : TranslationExclusion T F (Z.image act)
      ((δ/10^6/4)*(separationLevel (level τ δ) (δ/10^6))^2) η₀)
    {j : ℕ} (hj : j < L.steps) :
    ∀ C, DisjointTest T F (cutTests act L S (splitDepth x) j C)
      (cutTests act L S (splitDepth x) j (complementCut C))
      (level τ δ) (δ/10^6) (separationError (level τ δ) (δ/10^6) η₀) := by
  have pos := L.denom_pos j
  have upper := (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 (L.denom_le hj.le))).trans h.width
  exact cut_separations act S scale.zero scale.add h.large le_rfl
    (by positivity) upper (fun v hv => h.cap v (h.sub hv)) hz ht ht1 hd hd1 he hn T F ex

set_option maxHeartbeats 700000 in
theorem select (h : Adequate L S x t ε) (scale : Scales act D)
    (rt : Rates τ (clipSize τ δ) u ε ξ δ η)
    (he : 0 < ε) (he1 : ε ≤ 1) (sm : ξ ≤ ε^2/4)
    (inp : Input T b g c ξ)
    (norm : Normalized T c ξ (singles D L.ambient S t (selectionDepth x))
      (groups D L.ambient S t (selectionDepth x)))
    (dg : Moves T g (L.support act 0) (2*ε))
    (sep : ∀ j < L.steps, ∀ C, DisjointTest T F (cutTests act L S (splitDepth x) j C)
      (cutTests act L S (splitDepth x) j (complementCut C)) (level τ δ) (δ/10^6) u) :
    ∃ j < L.steps, ∃ q : ↥(L.products act j) → ℝ, IsLaw q ∧
      Result T F b g (fun i => |avgShift T q Subtype.val (c i)|)
        (singleTests act D L S t (splitDepth x) (selectionDepth x) j) τ (level τ δ) δ η := by
  have le : selectionDepth x ≤ L.depth := (Nat.le_succ _).trans h.price
  obtain ⟨j,hj,q,hq,avg⟩ := choose_average T scale le h.count he he1 h.enough rt.hx sm inp norm
  have m : Moves T g (L.products act j) (2*ε) :=
    fun p hp => dg _ (L.support_start (L.inside scale j hj hp))
  exact ⟨j,hj,q,hq,from_average T rt inp hq m (L.products_tests scale j)
    (h.req scale hj) avg (sep _ hj)⟩

def cutError (τ δ η₀ : ℝ) := separationError (level τ δ) (δ/10^6) η₀
def workError (τ δ η₀ η : ℝ) := tolerance τ δ (cutError τ δ η₀) η
def workPrecision (τ δ η₀ η : ℝ) := precision τ δ (cutError τ δ η₀) η

set_option maxHeartbeats 800000 in
theorem selected_ground
    (h : Adequate L S x t (workError τ δ η₀ η)) (scale : Scales act D)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η₀) (hη : 0 < η)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK x)
    (hn : Tree.levels (cutError τ δ η₀/2) ≤ x)
    (ex : TranslationExclusion T F (Z.image act)
      ((δ/10^6/4)*(separationLevel (level τ δ) (δ/10^6))^2) η₀)
    (inp : Input T b g c (workPrecision τ δ η₀ η))
    (norm : Normalized T c (workPrecision τ δ η₀ η)
      (singles D L.ambient S t (selectionDepth x)) (groups D L.ambient S t (selectionDepth x)))
    (dg : Moves T g (L.support act 0) (2*workError τ δ η₀ η)) :
    ∃ j < L.steps, ∃ q : ↥(L.products act j) → ℝ, IsLaw q ∧
      Result T F b g (fun i => |avgShift T q Subtype.val (c i)|)
        (singleTests act D L S t (splitDepth x) (selectionDepth x) j) τ (level τ δ) δ η := by
  have hu : 0 < cutError τ δ η₀ :=
    separationError_pos (level_bounds ht ht1 hd hd1).1 (by positivity) he
  obtain ⟨rt,pos,one,_,sm,_⟩ := cut_rates ht ht1 hd hd1 hu hη
  exact select h scale rt pos one sm inp norm dg fun _ hj =>
    h.separates scale hz ht ht1 hd hd1 he hn ex hj

#print axioms Adequate.separates
#print axioms select
#print axioms selected_ground
end ConcreteF.TriEnergy.Signed
