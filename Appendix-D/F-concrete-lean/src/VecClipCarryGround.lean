import VecClipPack
import SignedCutCommon
import VecClipRates

/-!
# Positive transfer for a scalar action over the given number field

The motion tests are full bounded-depth translation and dilation lists.
All cuts and singletons use one law at a single selected stage. The only
row input beyond the positive witnesses is the translation exclusion (5).
-/
open scoped Classical BigOperators
open RationalSections.Localization (AllPlaces PrimeOf)
open ConcreteF.Final ExplicitCurve
noncomputable section
namespace ConcreteF.TriEnergy.Positive
open Signed

variable {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {S U : Places} {t : ℝ} {d : ℕ} {L : Layers}

theorem group_sub_single (C : Cut ↥S) (i : ↥S) (hi : C i = true) :
    groups D U S t d C ⊆ Signed.singles D U S t d i := by
  intro g hg
  obtain ⟨y,small,width,amb,rfl⟩ := dTest_mem.mp hg
  refine dTest_mem.mpr ⟨y,small,?_,amb,rfl⟩
  intro v hv
  rw [Finset.mem_singleton.mp hv]
  exact width _ ((restrictPlaces_mem C i.val).mpr ⟨i.property,hi⟩)

variable (T : Table Ground) {f : ↥S → T.Point → ℝ} {g : T.Point → ℝ}
  {ε ξ τ δ η η₀ : ℝ}

set_option maxHeartbeats 500000 in
theorem select_mixed (scale : Scales act D)
    (le : d ≤ L.depth) (card : L.components = familyLen ↥S)
    (he : 0 < ε) (he1 : ε ≤ 1) (hn : 4 ≤ (L.steps:ℝ)*ε^2)
    (hx : 0 ≤ ξ) (tiny : ξ ≤ ε^2/4)
    (inp : Family T f (Signed.singles D L.ambient S t d) ξ) :
    ∃ j < L.steps, ∃ q : ↥(L.products act j) → ℝ, IsLaw q ∧
      Mixed T f q (fun _ => L.tests act j) (normals D L.ambient S t d) ε := by
  have eq : L.products act = fun j =>
      Common.productSet (L.support act (j+1)) (familyLen ↥S) := by
    funext j
    rw [Layers.products,card]
  exact pack_common T (L.support act) (L.products act) (L.tests act)
    he he1 hn hx tiny inp group_sub_single eq
    (fun j _ => L.one_mem scale j) (fun j _ => L.commute scale j)
    (L.inside scale) (L.tr scale)
    (fun j hj => normal_stable (L := L) (S := S) (t := t) scale le hj)

def compareRate (τ δ η₀ : ℝ) := separationError (level τ δ) (δ/10^6) η₀

def compareMass (τ δ : ℝ) :=
  (δ/10^6/4)*(separationLevel (level τ δ) (δ/10^6))^2

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 6000 in
theorem carry_ground {x y n : ℕ} (scale : Scales act D)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he₀ : 0 < η₀)
    (rates : Rates τ (clipSize τ δ) (compareRate τ δ η₀) ε ξ δ η)
    (he : 0 < ε) (he1 : ε ≤ 1) (tiny : ξ ≤ ε^2/4)
    (steps : 4 ≤ (L.steps : ℝ)*ε^2)
    (card : L.components = familyLen ↥S) (sub : S ⊆ L.ambient)
    (hn : primeP ≤ n) (ny : n ≤ y) (yx : E (E y) ≤ x)
    (de : E (E x) + 1 ≤ L.depth)
    (width : 4*(2*L.denom L.steps) ≤ y)
    (pt : ((2*L.denom 0 : ℕ):ℝ)⁻¹ ≤ t)
    (height : Tree.levels (compareRate τ δ η₀/2) ≤ y)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ L.ambient → Ideal.absNorm v.asIdeal ≤ P y)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK n)
    (F : T.Active → Prop) (ex : TranslationExclusion T F (Z.image act) (compareMass τ δ) η₀)
    (inp : Family T f (Signed.singles D L.ambient S t (E (E x))) ξ)
    (hg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (full : Moves T g (L.support act 0) (2*ε)) :
    ∃ j < L.steps, ∃ q : ↥(L.products act j) → ℝ, IsLaw q ∧
      Result T F (radial T f (fullCut ↥S)) g
        (fun i => avgShift T q Subtype.val (f i))
        (singleTests act D L S t (E (E y)) (E (E x)) j) τ (level τ δ) δ η := by
  obtain ⟨j,hj,q,hq,avg⟩ := select_mixed T scale ((Nat.le_succ _).trans de) card
    he he1 steps rates.hx tiny inp
  have wh : 4*(2*L.denom j) ≤ y :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (L.denom_le hj.le))).trans width
  have yx' : y ≤ x := (E.grows y).trans ((E.grows _).trans yx)
  have base : 0 < 2*L.denom 0 := Nat.mul_pos (by decide) (L.denom_pos 0)
  have wind : ((2*L.denom j : ℕ):ℝ)⁻¹ ≤ t :=
    (inv_anti₀ (Nat.cast_pos.mpr base) (Nat.cast_le.mpr
      (Nat.mul_le_mul_left _ (L.denom_le (Nat.zero_le _))))).trans pt
  have hy : primeP ≤ E (E y) := hn.trans (ny.trans ((E.grows y).trans (E.grows _)))
  have req := all_requests (j := j) scale hy yx sub
    (fun v hv => (cap v hv).trans (P.mono yx')) de (by omega) wind
  have sep := cut_separations act S scale.zero scale.add hn ny
    (by have h := L.denom_pos j; omega) wh
    (fun v hv => cap v (sub hv)) hz ht ht1 hd hd1 he₀ height T F ex
  refine ⟨j,hj,q,hq,?_⟩
  exact from_mixed T rates inp hg ng bg hq
    (fun _ h => full _ (L.support_start (L.inside scale j hj h)))
    (L.products_tests scale j) req avg sep

#print axioms select_mixed
#print axioms carry_ground
end ConcreteF.TriEnergy.Positive
