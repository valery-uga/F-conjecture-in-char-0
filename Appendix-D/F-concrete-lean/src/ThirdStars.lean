import ThirdControl
import LoneDilate

/-!
# Two bounded positive functions for a putative missing third point

Each comes from averaging a lone-point indicator on two rays. The same
two noncentral colors can be used for both stars.
-/
open scoped Classical
open ExplicitCurve (P E)
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TwoCenter (dilation lone_witness)
noncomputable section
namespace ConcreteF.Windows.Third

set_option maxHeartbeats 940000
set_option maxRecDepth 4096
variable {T : Table Ground} {u r t : ℕ} {B : Finset (RatFunc Ground)}
    {o g : RatFunc Ground}

structure DilationData (T : Table Ground) (x : RatFunc Ground) (j : ℕ)
    (f : T.Point → ℝ) : Prop where
  finite : FiniteVec T f
  nn : 0 ≤ f
  upper : ∀ i, f i ≤ 1
  norm : rootNorm T f ≤ 1
  moves : ∀ a : Groundˣ, RatFunc.C (a:Ground) ∈ opSet omegaK j →
    rootNorm T (shift T (dilation x a) f - f) ≤ (j:ℝ)⁻¹

theorem star (a : Rates u r t) (room : jump 7 u ≤ actionDepth) (core : Core T)
    (ng : g ≠ 0) (hs : B ⊆ opSet omegaK (u+u+6)) (pl : ∀ v ∈ B, v ∈ sectionPlane o g)
    (p : Paint) (x y z : ↥B) :
    ∃ f : T.Point → ℝ, DilationData T x (Row.maxCost t) f ∧
      ∀ (i : T.Active) (x' : RatFunc Ground), Thin (enlarged o g t) (T.colors i) p x x' y z →
        1/8 ≤ f (row T T.core i) := by
  have m := a.first.trans (max_ge t)
  have q (v : ↥B) : v.val ∈ opSet omegaK (Row.maxCost t) :=
    opSet_mono _ (a.short.trans (max_ge t)) (hs v.property)
  obtain ⟨f,hf,range,norm,acts,hit⟩ := lone_witness T (a.u100.trans m) (a.bound.trans room)
    core.tests core.expand p ng (pl _ x.property) (pl _ y.property) (pl _ z.property)
    (q x) (q y) (q z)
  refine ⟨f,⟨hf,fun i => (range i).1,fun i => (range i).2,norm,acts⟩,?_⟩
  intro i x' thin
  exact hit i thin.left thin.first thin.second (on_spokes
    (pl _ x.property) (pl _ y.property) (pl _ z.property) thin)

theorem both (a : Rates u r t) (room : jump 7 u ≤ actionDepth) (core : Core T)
    (ng : g ≠ 0) (hs : B ⊆ opSet omegaK (u+u+6)) (pl : ∀ v ∈ B, v ∈ sectionPlane o g)
    (p : Paint) (x x' y z : ↥B) :
    ∃ f f' : T.Point → ℝ, DilationData T x (Row.maxCost t) f ∧
      DilationData T (x.val+(x'.val-x.val)) (Row.maxCost t) f' ∧
      ∀ i : T.Active, failure T B (enlarged o g t) (p,x,x',y,z) i →
        Weak B (T.colors i) ∧ 1/8 ≤ f (row T T.core i) ∧ 1/8 ≤ f' (row T T.core i) := by
  obtain ⟨f,hf,h⟩ := star a room core ng hs pl p x y z
  obtain ⟨f',hf',h'⟩ := star a room core ng hs pl p x' y z
  refine ⟨f,f',hf,by rwa [add_sub_cancel],?_⟩
  rintro i ⟨weak,thin⟩
  exact ⟨weak,h _ _ thin,h' _ _ thin.swap⟩

#print axioms star
#print axioms both
end ConcreteF.Windows.Third
