import ReturnMain

/-! Four simultaneous families on the original table and the three transformed coordinate systems. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.SecondChart (Good Bdd sec gT)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E H P Size)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Horizontal
variable {T : Table Ground} {p u b s r w x n d v j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {F : Face}
    {a y c : Pt Ground} {h : Good a y c} {K : Size}


def turned (g : Posn Ground) (star : Bool) (v : AllPlaces Ground) (d n : ℕ) :=
  (tests false star v n (loss d)).image fun y => g*y*g⁻¹

def simultaneous (T : Table Ground) (A : T.Active → Prop) (F : Face) (s d n : ℕ)
    (τ δ η : ℝ) :=
  ∃ (f : ↥(sites s) → T.Point → ℝ) (side : Fin 3 → ↥(sites s) → T.Point → ℝ),
    Family T f (fun i => tests false false i.val n (loss d)) η ∧
    (∀ k, Family T (side k) (fun i => turned (F.coord k) (Face.star k) i.val d n) η) ∧
    mass T.wt (fun i => A i ∧ ¬∃ l, τ ≤ atCore T (f l) i ∧ ∀ k, τ ≤ atCore T (side k l) i) ≤ δ

theorem turned_mono {star : Bool} {i : AllPlaces Ground}
    (big : primeP ≤ w) (wx : w ≤ x) (dn : d ≤ n) :
    turned m star i x d ⊆ turned m star i w n :=
  Finset.image_subset_image (test_mono big wx dn)

theorem simultaneous.later (a : simultaneous T A F s w n τ δ η)
    (big : primeP ≤ w) (sw : s ≤ w) (wx : w ≤ x) (dn : d ≤ n) :
    simultaneous T A F x x d τ δ η := by
  obtain ⟨f,side,mf,ms,cv⟩ := a
  let e := siteMap (sw.trans wx)
  refine ⟨Positive.pad e f,fun k => Positive.pad e (side k),
    mf.pad_to e (fun _ => test_mono big wx dn),
    fun k => (ms k).pad_to e (fun _ => turned_mono big wx dn),?_⟩
  refine (mass_mono T.wt_nn ?_).trans cv
  rintro i ⟨on,no⟩
  refine ⟨on,?_⟩
  rintro ⟨l,seen,all⟩
  exact no ⟨e l,by rw [Positive.pad_in]; exact seen,fun k => by dsimp only; rw [Positive.pad_in]; exact all k⟩

theorem turned_child {f : ↥(sites s) → (frame T m).Point → ℝ}
    (fam : Family (frame T m) f (fun i => tests false false i.val n (loss d)) η) :
    Family T (fromFrame T m f) (fun i => turned m false i.val d n) η := by
  refine frame_family fam ?_
  intro i g hg
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hg
  exact ⟨z,hz,by rw [inv_mul_cancel_right]⟩

theorem turned_star (west : Bool) {f : ↥(sites s) → (frame T m).Point → ℝ}
    (fam : Family (frame T m) f (fun i => starTests west i.val n (loss d)) η) :
    Family T (fromFrame T m f) (fun i => turned (m*starChart west) true i.val d n) η := by
  refine frame_family fam ?_
  intro i g hg
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hg
  exact ⟨_,Finset.mem_image.mpr ⟨z,hz,rfl⟩,by group⟩

#print axioms turned_star
end ConcreteF.Windows.Observe

