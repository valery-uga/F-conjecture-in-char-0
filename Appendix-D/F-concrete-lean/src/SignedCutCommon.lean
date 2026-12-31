import SignedCutOffers
import SignedCutStages
import VecClipCuts

/-!
# Applying the common average to all place components and all cuts

All supports, tests and contraction parameters are chosen before the
averaging weights. The same stage works for all singletons and all cuts.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed
open Common (productSet)

variable {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {S U : Places} {t : ℝ} {d : ℕ}

def singles (D : Groundˣ → Posn Ground) (U S : Places) (t : ℝ) (d : ℕ)
    (j : ↥S) := dTest D U {j.val} t d

def groups (D : Groundˣ → Posn Ground) (U S : Places) (t : ℝ) (d : ℕ)
    (C : Cut ↥S) := dTest D U (restrictPlaces C) t d

def normals (D : Groundˣ → Posn Ground) (U S : Places) (t : ℝ) (d : ℕ) :=
  normalizers (singles D U S t d) (groups D U S t d)

variable (T : Table Ground) {b g : T.Point → ℝ} {c : ↥S → T.Point → ℝ}
    {L : Layers} {ε ξ : ℝ}

theorem normal_stable (scale : Scales act D) (le : d ≤ L.depth)
    {j : ℕ} (hj : j < L.steps) (a : Posn Ground) (ha : a ∈ L.products act j)
    (i : Idx ↥S) (y : Posn Ground) (hy : y ∈ normals D L.ambient S t d i) :
    y*a*y⁻¹ ∈ L.support act j := by
  rcases i with _|(v|C)
  · have z : y = 1 := Finset.mem_singleton.mp hy
    rw [z,one_mul,inv_one,mul_one]
    exact L.inside scale j hj ha
  · exact L.nm scale j hj a ha (B := {v.val}) (r := t) le y hy
  · exact L.nm scale j hj a ha (B := restrictPlaces C) (r := t) le y hy

set_option maxHeartbeats 340000 in
theorem choose_average (scale : Scales act D)
    (le : d ≤ L.depth) (card : L.components = familyLen ↥S)
    (he : 0 < ε) (he1 : ε ≤ 1) (hn : 4 ≤ (L.steps:ℝ)*ε^2)
    (hx : 0 ≤ ξ) (small : ξ ≤ ε^2/4)
    (inp : Input T b g c ξ)
    (norm : Normalized T c ξ (singles D L.ambient S t d) (groups D L.ambient S t d)) :
    ∃ j < L.steps, ∃ q : ↥(L.products act j) → ℝ, IsLaw q ∧
      AverageData T b c q (fun _ => L.tests act j) (normals D L.ambient S t d) ε := by
  have step : L.products act = fun j => productSet (L.support act (j+1)) (familyLen ↥S) := by
    funext j
    rw [Layers.products,card]
  exact common_at T (L.support act) (L.products act) (L.tests act)
    (singles D L.ambient S t d) (groups D L.ambient S t d) he he1 hn hx small inp norm step
    (fun j _ => L.one_mem scale j) (fun j _ => L.commute scale j)
    (L.inside scale) (L.tr scale)
    (fun j hj => normal_stable (L := L) (S := S) (t := t) scale le hj)

/-- The final output lists before the averaging stage is selected. -/
def singleTests (act : Ground → Posn Ground) (D : Groundˣ → Posn Ground)
    (L : Layers) (S : Places) (t : ℝ) (d d' j : ℕ) (v : ↥S) :=
  placeShifts act {v.val} d (4*(2*L.denom j)) ∪ singles D L.ambient S t d' v

def cutTests (act : Ground → Posn Ground) (L : Layers) (S : Places) (d j : ℕ) (C : Cut ↥S) :=
  placeShifts act (restrictPlaces C) d (4*(2*L.denom j))

theorem all_requests {x j : ℕ}
    (scale : Scales act D) (hd : primeP ≤ d) (dx : d ≤ x)
    (sub : S ⊆ L.ambient)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ L.ambient → Ideal.absNorm v.asIdeal ≤ P x)
    (de : E (E x)+1 ≤ L.depth)
    (nx : 2*L.denom j ≤ x)
    (pt : ((2*L.denom j : ℕ):ℝ)⁻¹ ≤ t) :
    Requests (singleTests act D L S t d (E (E x)) j) (cutTests act L S d j)
      (fun _ => L.tests act j) (normals D L.ambient S t (E (E x))) := by
  have pos := L.denom_pos j
  have low : placeShifts act L.ambient (E (E x)+1) (2*L.denom j) ⊆ L.tests act j :=
    add_mono _ _ ((de.trans (L.depth_le (j+1))).trans (Nat.le_add_right _ _))
      (by positivity) le_rfl
  have h (A : Places) (hA : A ⊆ S) :=
    (fresh_contracts scale hd dx (by positivity) nx (hA.trans sub) cap pt).mono
      (Finset.Subset.refl _) low
  exact ⟨fun v => (h {v.val} (Finset.singleton_subset_iff.mpr v.property)).add_dilations,
    fun C => h _ (restrictPlaces_sub C)⟩

#print axioms choose_average
#print axioms all_requests
end ConcreteF.TriEnergy.Signed
