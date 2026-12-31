import VecClipPlaces
import SignedCutRates

/-!
# The disjoint comparison for all complementary cuts

The scalar test list, drift and depth bounds are shared. Each pair
of complementary cuts uses the full place lists at the same scale.
-/
open scoped Classical
open RationalSections.Localization (AllPlaces PrimeOf)
open ExplicitCurve
noncomputable section
namespace ConcreteF.TriEnergy.Signed

variable {S : Finset (AllPlaces Ground)}

def restrictPlaces (A : Cut ↥S) : Finset (AllPlaces Ground) :=
  (Finset.univ.filter (fun v : ↥S => A v)).image Subtype.val

theorem restrictPlaces_mem (A : Cut ↥S) (v : AllPlaces Ground) :
    v ∈ restrictPlaces A ↔ ∃ h : v ∈ S, A ⟨v,h⟩ = true := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact ⟨a.property,(Finset.mem_filter.mp ha).2⟩
  · rintro ⟨h,e⟩
    exact Finset.mem_image.mpr ⟨⟨v,h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩

theorem restrictPlaces_sub (A : Cut ↥S) : restrictPlaces A ⊆ S := by
  intro v hv
  exact ((restrictPlaces_mem _ _).mp hv).choose

theorem restrictPlaces_disjoint (A : Cut ↥S) :
    Disjoint (restrictPlaces A) (restrictPlaces (complementCut A)) := by
  refine Finset.disjoint_left.mpr ?_
  intro v hv hv'
  obtain ⟨h,e⟩ := (restrictPlaces_mem _ _).mp hv
  obtain ⟨_,ec⟩ := (restrictPlaces_mem _ _).mp hv'
  simp [complementCut,e] at ec

theorem restrictPlaces_union (A : Cut ↥S) :
    restrictPlaces A ∪ restrictPlaces (complementCut A) = S := by
  apply Finset.Subset.antisymm
  · exact Finset.union_subset (restrictPlaces_sub _) (restrictPlaces_sub _)
  intro v hv
  rw [Finset.mem_union,restrictPlaces_mem,restrictPlaces_mem]
  cases h : A ⟨v,hv⟩ with
  | true => exact Or.inl ⟨hv,h⟩
  | false => exact Or.inr ⟨hv,by simp [complementCut,h]⟩

variable {b t x : ℕ} {τ δ η : ℝ}

set_option maxHeartbeats 600000 in
theorem cut_separations (act : Ground → Posn Ground) (S : Finset (AllPlaces Ground))
    (zero : act 0 = 1) (add : ∀ a b, act (a+b) = act a * act b)
    (ht : primeP ≤ t) (tx : t ≤ x) (hb : 0 < b) (bx : b ≤ x)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ P x)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK t)
    (htau : 0 < τ) (htau1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η)
    (hn : Tree.levels (separationError (level τ δ) (δ/10^6) η/2) ≤ x)
    (B : Table Ground) (F : B.Active → Prop)
    (ex : TranslationExclusion B F (Z.image act)
      ((δ/10^6/4)*(separationLevel (level τ δ) (δ/10^6))^2) η) :
    ∀ A : Cut ↥S, DisjointTest B F (placeShifts act (restrictPlaces A) (E (E x)) b)
      (placeShifts act (restrictPlaces (complementCut A)) (E (E x)) b)
      (level τ δ) (δ/10^6) (separationError (level τ δ) (δ/10^6) η) := by
  intro A
  obtain ⟨p,q⟩ := level_bounds htau htau1 hd hd1
  have d : δ/10^6 ≤ 1 := by linarith only [hd1]
  apply disjoint_ground act _ _ zero add (restrictPlaces_disjoint A) ht tx hb bx _
    hz p q (by positivity) d he hn B F ex
  rw [restrictPlaces_union]
  exact cap

#print axioms restrictPlaces_disjoint
#print axioms cut_separations
end ConcreteF.TriEnergy.Signed
