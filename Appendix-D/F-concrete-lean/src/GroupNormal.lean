import GroupFrame

/-! Conjugation of the polynomial translation group. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.LabelHeight (sub sub_const sub_var)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.JointWindow (Layers)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (clipSize)
open LinearChild (loss)
open ExplicitCurve (E)
variable {I : Type} {Y : I → Finset (Posn Ground)} {D : I → AllPlaces Ground}
variable {d : ℕ} {R : Ground → Posn Ground}
open ConcreteF.SecondChart
open ConcreteF.TwoCenter (dilation dilation_apply)
open Regular (parentRow)
open RationalSections.LabelHeight (sub_comp)
variable {y z : Pt Ground} {v : AllPlaces Ground} {ρ : ℝ} {g : Posn Ground}

theorem Normalizes.mono (h : Normalizes v d g) {n : ℕ} (le : d ≤ n) :
    Normalizes v n g := by
  obtain ⟨a,b,c,u,eq,ma,mb,mc,l⟩ := h
  exact ⟨a,b,c,u,eq,opSet_mono _ le ma,opSet_mono _ le mb,opSet_mono _ le mc,l⟩

theorem affine_normal (hg : g ∈ affineOps y z v d ρ) (lo : ρ ≤ 1/2)
    (hm : C (sideM y z) ∈ opSet omegaK d) (fee : 2*ρ*placeNorm v (sideM y z) ≤ 1) :
    Normalizes v (d+3) g := by
  rcases Finset.mem_union.mp hg with k|k
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp k
    obtain ⟨b,c⟩ := Signed.mem_addWin.mp ha
    exact (base_normal b ((c _ (Finset.mem_singleton_self _)).trans (by linarith only [lo]))).mono
      (Nat.le_add_right _ 3)
  rcases Finset.mem_union.mp k with k|k
  · obtain ⟨r,m,n,rfl⟩ := Signed.extMul_mem.mp k
    exact (dilation_normal m (near_two _ (n _ (Finset.mem_singleton_self _)) (by linarith only [lo]))).mono
      (Nat.le_add_right _ 3)
  obtain ⟨r,m,n,rfl⟩ := Signed.extMul_mem.mp k
  exact row_normal m (n _ (Finset.mem_singleton_self _)) lo hm fee

variable {n : ℕ} {τ : ℝ}

theorem affine_narrow (dep : d ≤ n) (le : ρ ≤ τ) :
    affineOps y z v d ρ ⊆ affineOps y z v n τ := by
  have ext (F : Groundˣ → Posn Ground) :
      Signed.extMul F {v} ρ d ⊆ Signed.extMul F {v} τ n := by
    intro g hg
    obtain ⟨a,m,w,rfl⟩ := Signed.extMul_mem.mp hg
    exact Signed.extMul_mem.mpr ⟨a,opSet_mono _ dep m,fun q l => (w q l).trans le,rfl⟩
  refine Finset.union_subset_union (Finset.image_mono _ ?_) (Finset.union_subset_union (ext _) (ext _))
  intro a ha
  obtain ⟨m,w⟩ := Signed.mem_addWin.mp ha
  exact Signed.mem_addWin.mpr ⟨opSet_mono _ dep m,fun q l => (w q l).trans le⟩

#print axioms affine_normal
end ConcreteF.Windows.Observe
