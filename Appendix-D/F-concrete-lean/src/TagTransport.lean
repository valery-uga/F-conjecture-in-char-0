import TagStage

/-! Transport the same constant family through each of the two comparison charts. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono sites_fin)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 530000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def Charts (m : Posn Ground) (h : RatFunc Ground) :=
  ∀ z, Row.motion h z * m = m * moveConst z

variable {T : Table Ground} {s d w : ℕ} {η : ℝ} {m : Posn Ground} {h : RatFunc Ground}

theorem charts_mid {x y z : Pt Ground} (q : Good x y z) : Charts (bt q) X := by
  intro u
  ext1 R
  change C u * X + X * dT q R = X * dT q (C u + R)
  rw [map_add,show dT q (C u) = C u by simp [dT,U,V,sub_const]]
  ring

theorem charts_parent {x y z : Pt Ground} (q : Good x y z) :
    Charts (gT q) (sec z-sec y) := by
  intro u
  ext1 R
  change C u * (sec z-sec y) + gT q R = gT q (C u + R)
  rw [gT_apply,gT_apply,map_add,show U q (C u) = C u by simp [U,sub_const]]
  ring

theorem placed.push {f : ↥(sites s) → T.Point → ℝ}
    (a : placed T 1 s d w η f) (c : Charts m h) :
    placed T h s d w η (fun v => shift T m (f v)) := by
  obtain ⟨r,hr,dr⟩ := a.motion
  refine ⟨fun i => (a.finite i).shift m,fun i => shift_nonneg T m (a.pos i),?_,r,hr,?_⟩
  · simpa only [sqNorm_shift] using a.size
  intro i u hu
  obtain ⟨z,hz,small,rfl⟩ := (placeShifts_mem _ _).mp hu
  rw [←shift_mul,c z,shift_mul,rootNorm_shift_sub]
  exact dr i _ ((placeShifts_mem _ _).mpr ⟨z,hz,small,by simp [Row.motion,moveConst]⟩)

theorem back_value (hm : small omegaK actionDepth m) (f : T.Point → ℝ) (i : T.Active)
    (safe : (T.back m i).1.val ∈ T.safeOut omegaK actionDepth) :
    atCore T (shift T m f) i = atCore T f (T.back m i) := by
  have eq := T.shuffle_position hm safe
  rw [T.shuffle_back] at eq
  change f (m⁻¹*i.1.val,i.2) = f ((T.back m i).1.val,(T.back m i).2)
  rw [T.back_row,eq,inv_mul_cancel_left]

#print axioms charts_mid
#print axioms charts_parent
#print axioms placed.push
#print axioms back_value
end ConcreteF.Windows
