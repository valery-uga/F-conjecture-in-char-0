import ObserveInput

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

theorem plain (big : primeP ≤ x) (hm : m ≤ P x) (xd : x ≤ d)
    (hv : v ∈ sites x) (dir : Direction linear false x a b c)
    (list : InnerList linear v x d u y z) :
    Nonempty (Prepared false v m x d (poly a b c) (fun i => poly (u i) (y i) (z i))) := by
  obtain ⟨p,inj,cap⟩ := near_shifts big hm
  have sh (i) : C (1:Ground) ∈ opSet omegaK (E x) ∧ C (p i) ∈ opSet omegaK (E x) :=
    ⟨by rw [map_one]; exact opSet_one _ _,(cap i).1⟩
  have cl (i) : placeNorm v ((1:Ground)-1) ≤ (x:ℝ)⁻¹ ∧ placeNorm v (p i) ≤ (x:ℝ)⁻¹ :=
    ⟨by rw [sub_self,map_zero]; positivity,((cap i).2 v hv).le⟩
  obtain ⟨ha,hb,hc⟩ := dir.depth
  cases linear
  · have nz := dir.quad rfl
    refine ⟨⟨BasisData.plainTwo nz b c u y z p inj,fun i => (cap i).1,sh,cl,
      fun _ h => by contradiction,?_,?_⟩⟩
    · exact BasisData.plain_two (placeNorm v) nz _ _ (inverse_cost big ha) (direct_cost big hb)
        (direct_cost big hc) (double_cost big ha) (fun i => (list.widths i).1)
        (fun i => (list.widths i).2.1) (fun i => (list.widths i).2.2)
    intro i
    obtain ⟨hu,hy,hz⟩ := list.depth i
    have f := ratio_depth xd hu ha
    have g := next_coord (by omega : x+1 ≤ d+3) hy f (opSet_mono _ xd hb) (twice_depth ha)
    have h := last_coord hz f g (opSet_mono _ xd ha) (opSet_mono _ xd hb) (opSet_mono _ xd hc)
    exact ⟨opSet_mono _ (by omega) f,opSet_mono _ (by omega) g,opSet_mono _ (by omega) h⟩
  obtain ⟨rfl,nz⟩ := dir.line rfl
  have zero : u = fun _ => 0 := funext (list.line rfl)
  subst u
  refine ⟨⟨BasisData.plainOne nz c y z p inj,fun i => (cap i).1,sh,cl,
    fun _ h => by contradiction,?_,?_⟩⟩
  · exact BasisData.plain_one (placeNorm v) nz _ _ (inverse_cost big hb) (direct_cost big hc)
      (fun i => (list.widths i).2.1) (fun i => (list.widths i).2.2)
  intro i
  obtain ⟨_,hy,hz⟩ := list.depth i
  have f := ratio_depth xd hy hb
  have g := next_coord (by omega : x ≤ d+3) hz f (opSet_mono _ xd hc) hb
  exact ⟨opSet_mono _ (by omega) f,opSet_mono _ (by omega) g,show C 0 ∈ _ by rw [map_zero]; exact opSet_zero _ _⟩

#print axioms plain
end ConcreteF.Windows.Observe
