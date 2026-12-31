import GroupTrack

/-! Assemble all quadratic translations from an affine family and a
quadratic direction, using a common assigned index. -/
open scoped Classical
open RatFunc (C X)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family singles)
open ConcreteF.LinearChild (loss pos)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
variable {K : ExplicitCurve.Size}
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {s d r t j : ℕ} {T : Table Ground}
    {f g : ↥(sites s) → T.Point → ℝ} {δ τ η α β : ℝ}

def lower (s d r : ℕ) (i : ↥(sites s)) :=
  singles (Row.motion 1) (sites s) d r i ∪ singles (Row.motion X) (sites s) d r i

def axes (s d r : ℕ) (i : ↥(sites s)) :=
  singles (Row.motion (X^2)) (sites s) d r i ∪ lower s d r i

theorem axis_hit {i : ↥(sites s)} {v : Ground} (h : RatFunc Ground)
    (hv : C v ∈ opSet omegaK d) (small : RationalSections.Localization.placeNorm i.val v ≤ (r:ℝ)⁻¹) :
    Row.motion h v ∈ singles (Row.motion h) (sites s) d r i :=
  (placeShifts_mem _ _).mpr ⟨v,hv,fun _ l => by rw [Finset.mem_singleton.mp l]; exact small,rfl⟩

theorem poly_axes (a : Family T f (axes s d r) η) :
    Family T f (fun i => polySet i.val d (r:ℝ)⁻¹) (4*η) := by
  refine family_four a ?_
  intro i v hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨x,y,z,rfl,_,hx,hy,hz,px,py,pz⟩ := mem_box.mp hu
  have zero : C (0:Ground) ∈ opSet omegaK d := by rw [map_zero]; exact opSet_zero _ _
  refine ⟨_,Finset.mem_union_left _ (axis_hit _ hx px),
    _,Finset.mem_union_right _ (Finset.mem_union_right _ (axis_hit _ hy py)),
    _,Finset.mem_union_right _ (Finset.mem_union_left _ (axis_hit _ hz pz)),
    _,Finset.mem_union_left _ (axis_hit _ zero (by rw [map_zero]; positivity)),?_⟩
  ext1 w
  simp only [poly,translation_apply,Equiv.Perm.mul_apply,Row.motion,map_zero]
  ring

theorem lower_comm (i : ↥(sites s)) (y : Posn Ground) (hy : y ∈ lower s d r i) (v : Ground) :
    Commute y (Row.motion (X^2) v) := by
  rcases Finset.mem_union.mp hy with a|a
  · obtain ⟨z,_,_,rfl⟩ := (placeShifts_mem _ _).mp a
    exact JointWindow.shift_commute _ _ _ _
  obtain ⟨z,_,_,rfl⟩ := (placeShifts_mem _ _).mp a
  exact JointWindow.shift_commute _ _ _ _

theorem three (big : primeP ≤ t) (late : E t ≤ r)
    (ht : loss t ≤ τ) (ht1 : τ ≤ 1) (hd : loss t ≤ δ) (hd1 : δ ≤ 1) (he : loss t ≤ η)
    (a : Family T f (lower s (rise K j (E (E r))) (E (E r))) (loss (E t)))
    (b : placed T (X^2) s (rise K (j+5) r) r (loss (E t)) g)
    {A : ↥(sites s) → T.Active → Prop}
    (fa : Tracks T A f τ α) (fb : Tracks T A g τ β)
    :
    ∃ z : ↥(sites s) → T.Point → ℝ,
      Family T z (fun i => polySet i.val (rise K j (E (E r))) (E (E r):ℝ)⁻¹) (4*η) ∧
      Tracks T A z (Signed.beta τ δ) (α+β+δ/16) := by
  obtain ⟨z,fam,miss⟩ := JointWindow.join_at_tail K j big late ht ht1 hd hd1 he a b lower_comm
  exact ⟨z,poly_axes fam,fa.join fb miss⟩

#print axioms three
end ConcreteF.Windows.Observe
