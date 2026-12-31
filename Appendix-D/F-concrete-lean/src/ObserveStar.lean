import ObservePlain

/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)

theorem starred_basis (big : primeP ≤ x) (hm : m ≤ P x) (xd : x ≤ d)
    (hv : v ∈ sites x) (dir : Direction linear true x a b c)
    (list : InnerList linear v x d u y z) :
    Nonempty (Prepared true v m x d (poly a b c) (fun i => poly (u i) (y i) (z i))) := by
  obtain ⟨p,inj,cap⟩ := near_units big hm
  have sh (i) : C (p i).val ∈ opSet omegaK (E x) ∧ C (0:Ground) ∈ opSet omegaK (E x) :=
    ⟨(cap i).1,by rw [map_zero]; exact opSet_zero _ _⟩
  have cl (i) : placeNorm v ((p i).val-1) ≤ (x:ℝ)⁻¹ ∧ placeNorm v 0 ≤ (x:ℝ)⁻¹ :=
    ⟨((cap i).2 v hv).le,by rw [map_zero]; positivity⟩
  obtain ⟨ha,hb,hc⟩ := dir.depth
  obtain ⟨nb,nc⟩ := dir.star rfl
  cases linear
  · have nz := dir.quad rfl
    refine ⟨⟨BasisData.starTwo nz nb nc u y z p inj,fun i => (cap i).1,sh,cl,
      fun _ _ => rfl,?_,?_⟩⟩
    · exact BasisData.star_two (placeNorm v) nz nb nc _ _ (inverse_cost big ha) (inverse_cost big hb)
        (inverse_cost big hc) (fun i => (list.widths i).1)
        (fun i => (list.widths i).2.1) (fun i => (list.widths i).2.2)
    intro i
    obtain ⟨hu,hy,hz⟩ := list.depth i
    have up : d+1 ≤ d+8 := by omega
    exact ⟨opSet_mono _ up (ratio_depth xd hz hc),opSet_mono _ up (ratio_depth xd hy hb),
      opSet_mono _ up (ratio_depth xd hu ha)⟩
  obtain ⟨rfl,_⟩ := dir.line rfl
  have zero : u = fun _ => 0 := funext (list.line rfl)
  subst u
  refine ⟨⟨BasisData.starOne nb nc y z p inj,fun i => (cap i).1,sh,cl,
    fun _ _ => rfl,?_,?_⟩⟩
  · exact BasisData.star_one (placeNorm v) nb nc _ _ (inverse_cost big hb) (inverse_cost big hc)
      (fun i => (list.widths i).2.1) (fun i => (list.widths i).2.2)
  intro i
  obtain ⟨_,hy,hz⟩ := list.depth i
  have up : d+1 ≤ d+8 := by omega
  exact ⟨opSet_mono _ up (ratio_depth xd hz hc),opSet_mono _ up (ratio_depth xd hy hb),
    show C 0 ∈ _ by rw [map_zero]; exact opSet_zero _ _⟩

theorem prepare (big : primeP ≤ x) (hm : m ≤ P x) (xd : x ≤ d)
    (hv : v ∈ sites x) (dir : Direction linear starred x a b c)
    (list : InnerList linear v x d u y z) :
    Nonempty (Prepared starred v m x d (poly a b c) (fun i => poly (u i) (y i) (z i))) := by
  cases starred
  · exact plain big hm xd hv dir list
  exact starred_basis big hm xd hv dir list

#print axioms prepare
end ConcreteF.Windows.Observe
