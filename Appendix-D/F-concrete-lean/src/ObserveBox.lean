import ObserveCommon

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
open ConcreteF.TriEnergy

def Inside (linear : Bool) (v : AllPlaces Ground) (d : ℕ) (r : ℝ) (h : RatFunc Ground) :=
  ∃ a b c, h = poly a b c ∧ (linear = true → a = 0) ∧
    C a ∈ opSet omegaK d ∧ C b ∈ opSet omegaK d ∧ C c ∈ opSet omegaK d ∧
    placeNorm v a ≤ r ∧ placeNorm v b ≤ r ∧ placeNorm v c ≤ r

def box (linear : Bool) (v : AllPlaces Ground) (d : ℕ) (r : ℝ) :=
  (opSet omegaK (d+4)).filter (Inside linear v d r)

variable {r t : ℝ} {h l : RatFunc Ground}

theorem mem_box : h ∈ box linear v d r ↔ Inside linear v d r h := by
  refine ⟨fun z => (Finset.mem_filter.mp z).2,fun z => Finset.mem_filter.mpr ⟨?_,z⟩⟩
  obtain ⟨a,b,c,rfl,_,ha,hb,hc,_⟩ := z
  exact poly_depth ha hb hc

theorem zero_box (hr : 0 ≤ r) : 0 ∈ box linear v d r := by
  have hz : C (0:Ground) ∈ opSet omegaK d := by rw [map_zero]; exact opSet_zero _ _
  have nn : placeNorm v 0 ≤ r := by rwa [map_zero]
  exact mem_box.mpr ⟨0,0,0,by simp [poly],fun _ => rfl,hz,hz,hz,nn,nn,nn⟩

theorem box_add (ah : h ∈ box linear v d r) (al : l ∈ box linear v d t) :
    h+l ∈ box linear v (d+1) (r+t) := by
  obtain ⟨a,b,c,rfl,li,ha,hb,hc,pa,pb,pc⟩ := mem_box.mp ah
  obtain ⟨u,y,z,rfl,lj,hu,hy,hz,pu,py,pz⟩ := mem_box.mp al
  refine mem_box.mpr ⟨a+u,b+y,c+z,?_,fun e => by rw [li e,lj e,zero_add],
    by rw [map_add]; exact opSet_add ha hu,by rw [map_add]; exact opSet_add hb hy,
    by rw [map_add]; exact opSet_add hc hz,
    ((placeNorm v).add_le _ _).trans (add_le_add pa pu),
    ((placeNorm v).add_le _ _).trans (add_le_add pb py),
    ((placeNorm v).add_le _ _).trans (add_le_add pc pz)⟩
  simp only [poly,map_add]
  ring

theorem box_mono (dx : d ≤ x) (rt : r ≤ t) :
    box linear v d r ⊆ box linear v x t := by
  intro h hi
  obtain ⟨a,b,c,eq,li,ha,hb,hc,pa,pb,pc⟩ := mem_box.mp hi
  exact mem_box.mpr ⟨a,b,c,eq,li,opSet_mono _ dx ha,opSet_mono _ dx hb,opSet_mono _ dx hc,
    pa.trans rt,pb.trans rt,pc.trans rt⟩

#print axioms box_add
end ConcreteF.Windows.Observe
