import MotionOps
import FolnerLaw
/-!
# Four successive abelian factors in the action on rational functions

Each factor commutes internally. For a generator g and a draw p of the
last factor, the identity g p = (q p) r leaves a correction r in the
smaller group. Neither the label nor its preimage is truncated in this
calculation.
-/

open scoped Classical Polynomial
open RationalSections.LabelHeight (sub sub_comp sub_var)
noncomputable section
namespace ConcreteF.Motions
namespace Split

variable {k : Type*} [Field k]
local notation "G" => Equiv.Perm (RatFunc k)

theorem unique_motion {a c : kˣ} {b e : k} {u h : (RatFunc k)ˣ} {v z : RatFunc k}
    (eq : motion a b u v = motion c e h z) :
    a = c ∧ b = e ∧ u = h ∧ v = z := by
  have hv : v = z := by simpa using congrArg (fun g : G => g 0) eq
  subst z
  have hu : u = h := Units.ext (by simpa using congrArg (fun g : G => g 1) eq)
  subst h
  have hx : sub a b RatFunc.X = sub c e RatFunc.X := by
    have t := congrArg (fun g : G => g RatFunc.X) eq
    simp only [motion_apply,add_right_inj] at t
    exact mul_left_cancel₀ u.ne_zero t
  have hp : Polynomial.C (a:k) * Polynomial.X + Polynomial.C b =
      Polynomial.C (c:k) * Polynomial.X + Polynomial.C e := by
    apply RatFunc.algebraMap_injective k
    rw [sub_var,sub_var] at hx
    simpa only [map_add,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X] using hx
  have c₀ := congrArg (fun p : k[X] => p.coeff 0) hp
  have c₁ := congrArg (fun p : k[X] => p.coeff 1) hp
  exact ⟨Units.ext (by simpa using c₁), by simpa using c₀,rfl,rfl⟩

theorem simple {w : k} {d : ℕ} {a : kˣ} {b : k} {u : (RatFunc k)ˣ} {v : RatFunc k}
    (hg : small w d (motion a b u v)) :
    RatFunc.C (a:k) ∈ opSet w d ∧ RatFunc.C b ∈ opSet w d ∧
      (u:RatFunc k) ∈ opSet w d ∧ v ∈ opSet w d := by
  obtain ⟨_,_,_,_,hc,he,hh,hz,eq⟩ := hg.represent
  obtain ⟨rfl,rfl,rfl,rfl⟩ := unique_motion eq
  exact ⟨hc,he,hh,hz⟩

def translations (g : G) := ∃ v, g = translation v
def scales (g : G) := ∃ u, g = scale u
def shifts (g : G) := ∃ b, g = baseShift b
def dilations (g : G) := ∃ a, g = baseScale a
def targetMaps (g : G) := ∃ u v, g = motion 1 0 u v
def withShift (g : G) := ∃ b u v, g = motion 1 b u v

structure Abelian {H : Type*} [Group H] (U : H → Prop) : Prop where
  one : U 1
  mul : ∀ {g h}, U g → U h → U (g*h)
  comm : ∀ {g h}, U g → U h → Commute g h

theorem translations_abelian : Abelian (translations (k := k)) where
  one := ⟨0, Equiv.Perm.ext (by intro x; simp)⟩
  mul := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,(translation_add x y).symm⟩
  comm := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    change translation x * translation y = _
    rw [← translation_add,← translation_add, add_comm]

theorem scales_abelian : Abelian (scales (k := k)) where
  one := ⟨1, Equiv.Perm.ext (by intro x; simp)⟩
  mul := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x*y,(scale_mul x y).symm⟩
  comm := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    change scale x * scale y = _
    rw [← scale_mul,← scale_mul, mul_comm]

theorem shifts_abelian : Abelian (shifts (k := k)) where
  one := ⟨0, Equiv.Perm.ext (by intro x; simp)⟩
  mul := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,(baseShift_add x y).symm⟩
  comm := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    change baseShift x * baseShift y = _
    rw [← baseShift_add,← baseShift_add, add_comm]

theorem dilations_abelian : Abelian (dilations (k := k)) where
  one := ⟨1, Equiv.Perm.ext (by intro x; simp)⟩
  mul := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x*y,(baseScale_mul x y).symm⟩
  comm := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    change baseScale x * baseScale y = _
    rw [← baseScale_mul,← baseScale_mul, mul_comm]

/-- Upper, quotient and kernel, as predicates on the ambient permutations. -/
def Step (w : k) (A U B : G → Prop) : Prop :=
  ∀ {d g}, A g → small w d g →
  ∃ q, U q ∧ small w d q ∧ ∀ p, U p → ∃ r, B r ∧ g*p = (q*p)*r

theorem scales_step (w : k) : Step w targetMaps scales translations := by
  rintro d g ⟨u,v,rfl⟩ hg
  refine ⟨scale u,⟨u,rfl⟩,small_scale (simple hg).2.2.1,?_⟩
  rintro _ ⟨h,rfl⟩
  let c := ((u*h : (RatFunc k)ˣ) : RatFunc k)
  have hc : c ≠ 0 := (u*h).ne_zero
  refine ⟨translation (c⁻¹*v),⟨_,rfl⟩,?_⟩
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply,motion_apply,scale_apply,translation_apply,sub_one_zero]
  rw [← mul_assoc, ← mul_assoc]
  change v + c*x = c*(c⁻¹*v + x)
  rw [mul_add,mul_inv_cancel_left₀ hc]

theorem shifts_step (w : k) : Step w withShift shifts targetMaps := by
  rintro d g ⟨b,u,v,rfl⟩ hg
  refine ⟨baseShift b,⟨b,rfl⟩,small_baseShift (simple hg).2.1,?_⟩
  rintro _ ⟨c,rfl⟩
  refine ⟨motion 1 0 (onUnit 1 (-(b+c)) u) (sub 1 (-(b+c)) v), ⟨_,_,rfl⟩,?_⟩
  rw [← baseShift_add]
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply,motion_apply,baseShift_apply,sub_one_zero,
    onUnit_val,map_add,map_mul,sub_comp,Units.val_one,one_mul,add_neg_cancel]

theorem dilations_step (w : k) : Step w (fun _ => True) dilations withShift := by
  intro d g _ hg
  obtain ⟨a,b,u,v,ha,_,_,_,rfl⟩ := hg.represent
  refine ⟨baseScale a,⟨a,rfl⟩,small_baseScale ha,?_⟩
  rintro _ ⟨c,rfl⟩
  refine ⟨motion 1 ((c:k)*b) (onUnit (a*c)⁻¹ 0 u) (sub (a*c)⁻¹ 0 v), ⟨_,_,_,rfl⟩,?_⟩
  rw [← baseScale_mul]
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply,motion_apply,baseScale_apply,sub_one_zero,
    onUnit_val,map_add,map_mul,sub_comp,Units.val_one,one_mul,mul_zero,add_zero,
    zero_add,inv_mul_cancel,mul_comm c a]

#print axioms scales_step
#print axioms shifts_step
#print axioms dilations_step
end Split
end ConcreteF.Motions
