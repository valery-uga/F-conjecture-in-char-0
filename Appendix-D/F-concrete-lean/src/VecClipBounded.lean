import VecClipSelected
import SignedCutSize

/-!
# The bounded lists for transferring a positive place family

The bounds are stated in terms of the integer x controlling the original
data. The requested tests can be fixed before selecting any average, at
one common output width. The translation exclusion is called at a mass
depending only on the coverage parameters, not on the later drift.
-/

open scoped Classical
open ConcreteF.Final ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces)
noncomputable section
namespace ConcreteF.TriEnergy.Positive
open Signed

variable {S U : Places} {x a : ℕ} {τ δ t η₀ η : ℝ}
    {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
    {T : Table Ground} {F : T.Active → Prop}
    {g : T.Point → ℝ} {f : ↥S → T.Point → ℝ}

/-- A size bound for the required mass only. The exclusion tolerance need
not be known when this parameter is fixed. -/
theorem compareMass_lower (hx : 10^6 ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ)
    (hd : (x:ℝ)⁻¹ ≤ δ) : ((x:ℝ)^65)⁻¹ ≤ compareMass τ δ := by
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have x1 : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  obtain ⟨a,b,_⟩ := cut_input_lower hx ht hd hd
  have bx : 128 ≤ x^6 := (show 128 ≤ x by omega).trans (Nat.le_self_pow (by decide) _)
  have lx : separationL (level τ δ) (δ/10^6) ≤ (x:ℝ)^24 := by
    have u := clip_ceiling_upper bx a b (by norm_num : (0:ℝ) ≤ 16)
      (by exact_mod_cast (show 16 ≤ x^6 by omega))
    simpa only [separationL,Nat.cast_pow,← pow_mul,show 6*4=24 by decide] using u
  have pl : 0 < level τ δ := lt_of_lt_of_le (by positivity) a
  have pd : 0 < δ/10^6 := lt_of_lt_of_le (by positivity) b
  have ld : 0 < separationL (level τ δ) (δ/10^6) :=
    lt_of_lt_of_le (by positivity) (Nat.le_ceil (16/((δ/10^6)*(level τ δ)^2)))
  have bound : ((x:ℝ)^31)⁻¹ ≤ separationLevel (level τ δ) (δ/10^6) := by
    rw [separationLevel,le_div_iff₀ (by positivity : 0 < 2*separationL (level τ δ) (δ/10^6))]
    have x2 : (2:ℝ) ≤ x := by exact_mod_cast (by omega : 2 ≤ x)
    calc
      _ ≤ ((x:ℝ)^31)⁻¹ * (x*(x:ℝ)^24) := by gcongr
      _ = ((x:ℝ)^6)⁻¹ := by field_simp
      _ ≤ _ := level_lower hx ht hd
  have d3 : ((x:ℝ)^3)⁻¹ ≤ δ/10^6/4 := by
    have x4 : (4:ℝ) ≤ x := by exact_mod_cast (by omega : 4 ≤ x)
    have x10 : (10:ℝ)^6 ≤ x := by exact_mod_cast hx
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),le_div_iff₀ (by norm_num : (0:ℝ)<10^6)]
    calc
      _ ≤ ((x:ℝ)^3)⁻¹*x*(x:ℝ) := by gcongr
      _ = (x:ℝ)⁻¹ := by field_simp
      _ ≤ _ := hd
  rw [compareMass]
  calc
    _ = ((x:ℝ)^3)⁻¹ * (((x:ℝ)^31)⁻¹)^2 := by field_simp
    _ ≤ _ := mul_le_mul d3 (pow_le_pow_left₀ (by positivity) bound 2) (sq_nonneg _) (by positivity)

/-- The final lists use the same width 1/E(x) for all places and stages. -/
def boundedTests (act : Ground → Posn Ground) (D : Groundˣ → Posn Ground)
    (U S : Places) (x : ℕ) (t : ℝ) (v : ↥S) :=
  placeShifts act {v.val} (splitDepth (E x)) (E x) ∪
    Signed.singles D U S t (selectionDepth (E x)) v

theorem bounded_inc {L : Layers} (adeq : Adequate L S (E x) t η)
    (j : ℕ) (hj : j < L.steps) (v : ↥S) :
    boundedTests act D L.ambient S x t v ⊆
      singleTests act D L S t (splitDepth (E x)) (selectionDepth (E x)) j v := by
  have p := L.denom_pos j
  have width := (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 (L.denom_le hj.le))).trans
    adeq.width
  exact Finset.union_subset_union (add_mono act _ le_rfl (by omega) width) (Finset.Subset.refl _)

theorem result_restrict {J : Type*} [Fintype J] {B : Table Ground}
    {y : J → B.Point → ℝ} {Y Z : J → Finset (Posn Ground)}
    {b h : B.Point → ℝ} {H : B.Active → Prop} {σ : ℝ}
    (r : Result B H b h y Y τ σ δ η) (le : ∀ i, Z i ⊆ Y i) :
    Result B H b h y Z τ σ δ η := by
  obtain ⟨c,e,m⟩ := r.motion
  exact ⟨r.finite,r.pos,r.size,⟨c,e,fun i p hp => m i p (le i hp)⟩,r.cover⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 6000 in
theorem select_fixed (hx : 10^6 ≤ x) (hp : primeP ≤ x)
    (hs : S.card ≤ x) (ha : 0 < a) (ax : a ≤ x) (sub : S ⊆ U)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ U → Ideal.absNorm v.asIdeal ≤ P x)
    (pt : (a:ℝ)⁻¹ ≤ t) (scale : Scales act D)
    (ht : (x:ℝ)⁻¹ ≤ τ) (ht1 : τ ≤ 1) (hd : (x:ℝ)⁻¹ ≤ δ) (hd1 : δ ≤ 1)
    (he : (x:ℝ)⁻¹ ≤ η₀) (hη : (x:ℝ)⁻¹ ≤ η)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK x)
    (ex : TranslationExclusion T F (Z.image act) (compareMass τ δ) η₀)
    (inp : Family T f (Signed.singles D U S t (selectionDepth (E x))) (((x:ℝ)^103)⁻¹))
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (placeShifts act U (E (selectionDepth (E x))) a) (((x:ℝ)^51)⁻¹)) :
    ∃ y : ↥S → T.Point → ℝ, Result T F (radial T f (fullCut ↥S)) g
      y (boundedTests act D U S x t) τ (level τ δ) δ η := by
  have p : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have pos := inv_pos.mpr p
  obtain ⟨ready,hn,price⟩ := layers_ready hx hp hs ha ax sub cap pt ht hd he hη
  let L := layersAt x a ha U S (workError τ δ η₀ η)
  have h1 : Family T f (Signed.singles D U S t (selectionDepth (E x)))
      (workPrecision τ δ η₀ η) :=
    Family.relax T inp (by positivity) (precision_lower hx ht hd he hη)
      (fun _ => Finset.Subset.refl _)
  have h2 : Moves T g (L.support act 0) (2*workError τ δ η₀ η) := by
    intro r hr
    have depth : L.support act 0 ⊆ placeShifts act U (E (selectionDepth (E x))) a :=
      add_mono _ _ price ha (by simp [L,layersAt,Layers.denom])
    have low : ((x:ℝ)^51)⁻¹ ≤ workError τ δ η₀ η := tolerance_lower hx ht hd he hη
    exact (dg r (depth hr)).trans (by linarith only [low,show 0 ≤ ((x:ℝ)^51)⁻¹ by positivity])
  have hz' (z) (hm : z ∈ Z) := opSet_mono omegaK (E.grows x) (hz z hm)
  obtain ⟨j,hj,q,_,out⟩ := selected_ground ready scale (pos.trans_le ht) ht1
    (pos.trans_le hd) hd1 (pos.trans_le he) (pos.trans_le hη) hz' hn ex h1 fg ng bg h2
  exact ⟨_,result_restrict out (bounded_inc ready j hj)⟩

#print axioms compareMass_lower
#print axioms select_fixed
end ConcreteF.TriEnergy.Positive
