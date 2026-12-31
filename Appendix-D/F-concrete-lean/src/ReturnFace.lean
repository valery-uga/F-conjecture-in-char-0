import ReturnFour

/-! Read the three transformed observations at one place on the original plane. -/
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


def onFace (T : Table Ground) (p : ℕ) (m : Posn Ground) (i : T.Active) :=
  Cert (plane p) (T.colors i) ∧ childAt (frame T m) p (frameRow T m i)

theorem face_shared (i) (on : onFace T p m i) : LinearChild.shared T p m i := by
  have eq : (frame T m).colors (frameRow T m i) = T.colors i ∘ m := funext (frame_colors T m i)
  exact ⟨on.1,eq ▸ on.2.2⟩

variable (z : Trio (frame T (gT h)) p s w n τ δ η)

def rowVector (z : Trio (frame T (gT h)) p s w n τ δ η) :=
  fromFrame T (gT h) z.main

def faceVectors (z : Trio (frame T (gT h)) p s w n τ δ η) :
    Fin 3 → ↥(sites s) → T.Point → ℝ :=
  ![rowVector z,fromFrame T (gT h) (z.side true),fromFrame T (gT h) (z.side false)]

theorem face_vectors (k) :
    Family T (faceVectors z k) (fun i => turned ((Face.mk a y c h).coord k) (Face.star k) i.val w n) η := by
  fin_cases k
  · exact turned_child z.family
  · have f := turned_star true (z.starred true)
    have eq : gT h * starChart true = west h := by simp [starChart,west,mul_assoc]
    rw [eq] at f
    exact f
  exact turned_star false (z.starred false)

theorem face_cover :
    mass T.wt (fun i => onFace T p (gT h) i ∧ ¬∃ l,
      τ ≤ atCore T (rowVector z l) i ∧ ∀ k, τ ≤ atCore T (faceVectors z k l) i) ≤ δ := by
  have miss := z.miss
  rw [←frame_mass] at miss
  refine (mass_mono T.wt_nn ?_).trans miss
  rintro i ⟨on,no⟩
  refine ⟨on.2,?_⟩
  rintro ⟨l,e,ok⟩
  apply no
  refine ⟨l,e,?_⟩
  intro k
  fin_cases k
  · exact e
  · exact ok true
  exact ok false

theorem face_main :
    mass T.wt (emptyAt T (onFace T p (gT h)) (rowVector z) τ) ≤ δ := by
  exact (mass_mono T.wt_nn (fun i bad =>
    ⟨bad.1,fun ⟨l,h,_⟩ => bad.2 ⟨l,h⟩⟩)).trans (face_cover z)

#print axioms face_cover
end ConcreteF.Windows.Observe

