import ObliqueInvariant

/-!
# The base center that contracts translations on the original side

In the chart multiplied by X the original displacement pulls back
to (1-c)/(X-c), where c is the pole of the reordered chart. A base
dilation there multiplies the displacement by the same parameter.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Motions ConcreteF.Final ConcreteF.TriEnergy ConcreteF.SecondChart
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Oblique
set_option maxHeartbeats 1150000
set_option maxRecDepth 4350
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def poleVector (c : Ground) : RatFunc Ground := C (1-c)/(X-C c)

variable {x y z : Pt Ground}

theorem pull_back (a : Good x y z) :
    (gT a * timesX : Posn Ground) (poleVector (pole x y z)) = sec x := by
  rw [Equiv.Perm.mul_apply,timesX_apply]
  have e (c : Ground) : X * poleVector c = displaced c := by
    rw [poleVector,displaced,←mul_div_assoc,mul_comm X]
  rw [e,gT_displaced]

theorem affine (a : Good x y z) (s : Ground) (R V : RatFunc Ground) :
    (gT a * timesX : Posn Ground) (R+C s*V) = (gT a * timesX : Posn Ground) R +
      C s * ((gT a * timesX : Posn Ground) V-sec y) := by
  simp only [Equiv.Perm.mul_apply,timesX_apply,gT_apply,U,map_add,map_mul,sub_const]
  ring

theorem scale_vector (c : Ground) (r : Groundˣ) :
    Child.base c r (poleVector c) = C r.val*poleVector c := by
  have non := PolePair.X_nonzero c
  have nr : C r.val ≠ 0 := (map_ne_zero _).mpr r.ne_zero
  rw [poleVector,Child.base_apply,map_div₀,sub_const,map_sub (sub _ _),sub_const,sub_var]
  have e := Child.base_X c r
  rw [Child.base_apply,sub_var] at e
  rw [e,add_sub_cancel_left,map_inv₀]
  field_simp

theorem scales (a : Good x y z) :
    Signed.Scales (Row.motion (sec x-sec y)) (act (gT a) (pole x y z)) := by
  refine ⟨by ext1 R; simp [Row.motion],Row.motion_add _,?_⟩
  intro r s
  let m : Posn Ground := gT a * timesX
  let c := pole x y z
  let V := poleVector c
  have eq (R) : Row.motion (sec x-sec y) s (m R) = m (R+C s*V) := by
    dsimp only [m,V,c]
    rw [Row.motion,translation_apply,add_comm,affine,pull_back]
  ext1 Q
  obtain ⟨R,rfl⟩ := m.surjective Q
  have turn (R) : act (gT a) c r (m R) = m (Child.base c r R) := by
    change (m*Child.base c r*m⁻¹) (m R) = _
    rw [Equiv.Perm.mul_apply,show m⁻¹ (m R) = R from m.symm_apply_apply _,Equiv.Perm.mul_apply]
  change act (gT a) c r (Row.motion (sec x-sec y) s (m R)) =
    Row.motion (sec x-sec y) (r.val*s) (act (gT a) c r (m R))
  rw [eq,turn,turn]
  have e : Child.base c r (R+C s*V) = Child.base c r R+C (r.val*s)*V := by
    have a : Child.base c r V = C r.val*V := scale_vector c r
    simp only [Child.base_apply,map_add,map_mul,sub_const] at a ⊢
    rw [a]
    ring
  rw [e]
  dsimp only [m,V,c]
  rw [affine,pull_back,Row.motion,translation_apply,add_comm]

theorem reversed {U : Groundˣ → Posn Ground} {d : RatFunc Ground}
    (h : Signed.Scales (Row.motion d) U) :
    Signed.Scales (Row.motion (-d)) U := by
  have e (s : Ground) : Row.motion (-d) s = Row.motion d (-s) := by
    rw [Row.motion,Row.motion,map_neg,neg_mul,mul_neg]
  refine ⟨by ext1 R; simp [Row.motion],Row.motion_add _,?_⟩
  intro r s
  rw [e,e,h.scale,mul_neg]

end ConcreteF.Oblique

namespace ConcreteF.Windows.Second

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)
    (p : b.scales.Draw) (j : TripleIndex) (k : Bool)

def center := pole (BranchGeometry.vertices b.scales p (pivot j k).val.1)
    (BranchGeometry.vertices b.scales p (pivot j k).val.2.1)
    (BranchGeometry.vertices b.scales p (pivot j k).val.2.2)

theorem center_short : C (b.center p j k) ∈ opSet omegaK b.testSize :=
  opSet_mono _ ((Nat.le_succ _).trans b.copy_test)
    (pole_mem (b.copy_small p _) (b.copy_small p _) (b.copy_small p _))

theorem center_scales :
    Signed.Scales (Row.motion (b.side p j)) (Oblique.act (b.flatChart p j k) (b.center p j k)) := by
  have q := Oblique.scales (b.scales.good p (pivot j k))
  cases k
  · have e := Oblique.reversed q
    rw [neg_sub] at e
    exact e
  exact q

#print axioms center_scales
end ConcreteF.Windows.Second
