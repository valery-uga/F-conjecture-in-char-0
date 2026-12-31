import TagMoveCenter

/-! Read a family on a normalized chart as functions on the original table. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.Pencil (frame frameRow frame_drift frame_mass frame_norm frame_colors)
open ConcreteF.TriEnergy.Positive (Family singles)
open ConcreteF.TriEnergy.Signed (atCore moveConst extMul_mem)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.SecondChart (Good gT sec pole)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {m : Posn Ground} {s d w : ℕ} {τ η : ℝ}
    {f : ↥(sites s) → (frame T m).Point → ℝ}
    {Y Z : ↥(sites s) → Finset (Posn Ground)}

def fromFrame (T : Table Ground) (m : Posn Ground)
    (f : ↥(sites s) → (frame T m).Point → ℝ) (i : ↥(sites s)) := TriEnergy.shift T m (f i)

theorem frame_family (fam : Family (frame T m) f Y η)
    (eq : ∀ i, ∀ a ∈ Z i, ∃ b ∈ Y i, m*b = a*m) :
    Family T (fromFrame T m f) Z η := by
  obtain ⟨r,hr,dr⟩ := fam.motion
  refine ⟨fun i => (show FiniteVec T (f i) from fam.finite i).shift m,
    fun i => shift_nonneg T m (fam.pos i),?_,r,hr,?_⟩
  · refine (Finset.sum_le_sum (fun i _ => ?_)).trans fam.size
    rw [←rootNorm_sq,←rootNorm_sq,fromFrame,frame_norm]
  intro i a ha
  obtain ⟨b,hb,op⟩ := eq i a ha
  rw [fromFrame,frame_drift T m _ op]
  exact dr i b hb

theorem frame_coverage {F : T.Active → Prop} {G : (frame T m).Active → Prop}
    (inc : ∀ i, F i → G (frameRow T m i)) :
    mass T.wt (emptyAt T F (fromFrame T m f) τ) ≤ mass (frame T m).wt (emptyAt (frame T m) G f τ) := by
  rw [←frame_mass]
  exact mass_mono T.wt_nn (fun i a => ⟨inc i a.1,fun ⟨v,hv⟩ => a.2 ⟨v,hv⟩⟩)

variable {x y z : Pt Ground} {h : Good x y z}

theorem frame_const {u : ↥(sites s) → (frame T (gT h)).Point → ℝ}
    (fam : Family (frame T (gT h)) u (singles moveConst (sites s) d w) η) :
    placed T (sec z-sec y) s d w η (fromFrame T (gT h) u) := by
  refine frame_family fam ?_
  intro i a ha
  obtain ⟨b,mb,wb,rfl⟩ := (placeShifts_mem _ _).mp ha
  exact ⟨moveConst b,(placeShifts_mem _ _).mpr ⟨b,mb,wb,rfl⟩,(charts_parent h b).symm⟩

theorem frame_dilation {u : ↥(sites s) → (frame T (gT h)).Point → ℝ}
    (fam : Family (frame T (gT h)) u (scalarsAt (rowOp (-(pole x y z)) 0) s w d) η) :
    Family T (fromFrame T (gT h) u) (scalarsAt (childRow h) s w d) η := by
  refine frame_family fam ?_
  intro i a ha
  obtain ⟨b,mb,wb,rfl⟩ := extMul_mem.mp ha
  exact ⟨_,extMul_mem.mpr ⟨b,mb,wb,rfl⟩,by rw [childRow,inv_mul_cancel_right]⟩

#print axioms frame_dilation
#print axioms frame_const
end ConcreteF.Windows.Regular
