import PoleAllLocal

/-! A finite list of candidate pole charts, independent of the final drift. -/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Physical ConcreteF.Motions
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (P E)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.PoleWork
set_option maxHeartbeats 1050000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x : ℕ}
open LinearChild (Window synchronized joinLevel triangle shared)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.Confine (share weight_law weight_unit weight_drift)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ExplicitCurve (H Size)
variable {t : ℕ} {η : ℝ}
open Observe.Horizontal (flip flip_apply)
open ConcreteF.Pencil (frame frameRow frame_mass frame_drift frame_colors frame_norm)
open ConcreteF.SecondChart (sec Bdd seen_three)

theorem flip_small : small omegaK 1 flip := by
  refine small_motion ?_ ?_ ?_ (opSet_one _ _)
  · rw [Units.val_neg,Units.val_one,map_neg,map_one]
    exact opSet_neg (opSet_one _ 0)
  · rw [map_one]; exact opSet_one _ _
  rw [Units.val_neg,Units.val_one]
  exact opSet_neg (opSet_one _ 0)

theorem twice (u : RatFunc Ground) : flip (flip u) = u := by
  rw [flip_apply,flip_apply,map_sub,map_one,sub_comp]
  simp [sub_one_zero]

theorem flip_X : flip X = X := by
  rw [flip_apply,sub_var]
  simp

theorem flip_label (a b : Ground) :
    flip (sec (a,b)) = sec (a,1-a-b) := by
  simp only [flip_apply,sec,lin,map_add,map_mul,sub_const,sub_var,Units.val_neg,
    Units.val_one,map_neg,map_one,map_sub]
  ring

theorem frame_child (i : T.Active) (h : childAt T p i) :
    childAt (frame T flip) (p+2) (frameRow T flip i) := by
  have c : (frame T flip).colors (frameRow T flip i) = T.colors i ∘ flip :=
    funext (frame_colors _ _ _)
  unfold childAt
  rw [c]
  constructor
  · rw [seen_three]
    have zero : flip 0 = 1 := by rw [flip_apply,map_zero,sub_zero]
    have one : flip 1 = 0 := by rw [flip_apply,map_one,sub_self]
    simp only [Function.comp_apply,zero,one,flip_X]
    rw [←seen_three.mp h.1]
    ext; simp; tauto
  refine h.2.map flip_small ?_ (fun x _ => by rw [Function.comp_apply,twice])
  intro z hz
  obtain ⟨⟨a,b⟩,mem,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨ha,hb⟩ := (mem_points _).mp mem
  rw [flip_label]
  refine Finset.mem_image.mpr ⟨_,(mem_points (a,1-a-b)).mpr ⟨opSet_mono _ (Nat.le_add_right _ 2) ha,?_⟩,rfl⟩
  simp only [map_sub,map_one]
  exact opSet_sub (opSet_sub (opSet_one _ _) ha) (opSet_mono _ (Nat.le_succ _) hb)

def reflected := (1:RatFunc Ground)/(X-1)

theorem flip_motion (s : Ground) :
    Observe.Horizontal.flip*Row.motion pole s = Row.motion reflected s*Observe.Horizontal.flip := by
  ext1 R
  simp only [Equiv.Perm.mul_apply,Row.motion,translation_apply,flip_apply,pole,reflected,
    map_add,map_mul,sub_const,map_div₀,map_one,sub_var,Units.val_neg,Units.val_one,map_neg]
  rw [show -(1:RatFunc Ground)*X+1 = -(X-1) by ring,div_neg]
  ring

#print axioms frame_child
#print axioms flip_motion
end ConcreteF.Windows.PoleWork
