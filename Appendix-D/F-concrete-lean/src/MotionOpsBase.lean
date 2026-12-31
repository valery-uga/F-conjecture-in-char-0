import MarksOps

/-!
# Changes of coordinates on rational sections

Here multiplication of permutations is composition, so that (g*h) x = g (h x).
Substitution on the base composes in reverse order.
-/

open scoped Classical
open RationalSections.LabelHeight (sub sub_comp sub_const sub_var)
noncomputable section
namespace ConcreteF.Motions

variable {k : Type*} [Field k]

@[simp] theorem sub_one_zero (x : RatFunc k) : sub (1:kˣ) 0 x = x := by
  apply (sub (1:kˣ) 0).injective
  rw [sub_comp,one_mul,mul_zero,zero_add]

def translation (v : RatFunc k) : Equiv.Perm (RatFunc k) := Equiv.addLeft v

def scale (u : (RatFunc k)ˣ) : Equiv.Perm (RatFunc k) := Equiv.mulLeft₀ u u.ne_zero

def baseShift (b : k) : Equiv.Perm (RatFunc k) := (sub 1 b).toEquiv

def baseScale (a : kˣ) : Equiv.Perm (RatFunc k) := (sub a 0).toEquiv

def onUnit (a : kˣ) (b : k) (u : (RatFunc k)ˣ) : (RatFunc k)ˣ :=
  Units.mk0 (sub a b u) ((map_ne_zero (sub a b)).mpr u.ne_zero)

def motion (a : kˣ) (b : k) (u : (RatFunc k)ˣ) (v : RatFunc k) :
    Equiv.Perm (RatFunc k) :=
  translation v * scale u * (sub a b).toEquiv

@[simp] theorem translation_apply (v x : RatFunc k) :
    translation v x = v + x := rfl

@[simp] theorem scale_apply (u : (RatFunc k)ˣ) (x : RatFunc k) :
    scale u x = (u : RatFunc k)*x := rfl

@[simp] theorem baseShift_apply (b : k) (x : RatFunc k) :
    baseShift b x = sub 1 b x := rfl

@[simp] theorem baseScale_apply (a : kˣ) (x : RatFunc k) :
    baseScale a x = sub a 0 x := rfl

@[simp] theorem onUnit_val (a : kˣ) (b : k) (u : (RatFunc k)ˣ) :
    (onUnit a b u : RatFunc k) = sub a b u := rfl

@[simp] theorem motion_apply (a : kˣ) (b : k) (u : (RatFunc k)ˣ) (v x : RatFunc k) :
    motion a b u v x = v + (u : RatFunc k)*sub a b x := rfl

theorem translation_add (v z : RatFunc k) :
    translation (v+z) = translation v * translation z := by
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply,translation_apply,add_assoc]

theorem scale_mul (u h : (RatFunc k)ˣ) : scale (u*h) = scale u * scale h := by
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply,scale_apply,Units.val_mul,mul_assoc]

theorem baseShift_add (b e : k) :
    baseShift (b+e) = baseShift b * baseShift e := by
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply,baseShift_apply,sub_comp,Units.val_one,one_mul]

theorem baseScale_mul (a c : kˣ) :
    baseScale (a*c) = baseScale a * baseScale c := by
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply,baseScale_apply,sub_comp,mul_zero,zero_add,mul_comm c a]

theorem motion_mul (a : kˣ) (b : k) (u : (RatFunc k)ˣ) (v : RatFunc k)
    (c : kˣ) (e : k) (h : (RatFunc k)ˣ) (z : RatFunc k) :
    motion a b u v * motion c e h z =
      motion (c*a) ((c:k)*b+e) (u*onUnit a b h) (v + ↑u*sub a b z) := by
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply,motion_apply,map_add,map_mul,sub_comp,Units.val_mul,onUnit_val]
  ring

theorem sub_inverse (a : kˣ) (b : k) (x : RatFunc k) :
    sub a⁻¹ (-(((a⁻¹:kˣ) : k)*b)) (sub a b x) = x := by
  rw [sub_comp,mul_inv_cancel, mul_neg, ← mul_assoc, ← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul, neg_add_cancel,
    sub_one_zero]

theorem motion_inv (a : kˣ) (b : k) (u : (RatFunc k)ˣ) (v : RatFunc k) :
    (motion a b u v)⁻¹ =
      let c := a⁻¹
      let e := -((c:k)*b)
      let h := (onUnit c e u)⁻¹
      motion c e h (-((h : RatFunc k) * sub c e v)) := by
  apply inv_eq_of_mul_eq_one_left
  apply Equiv.Perm.ext
  intro x
  let c := a⁻¹
  let e := -((c:k)*b)
  let h := (onUnit c e u)⁻¹
  change -((h : RatFunc k)*sub c e v) + (h:RatFunc k)*sub c e (v + (u : RatFunc k)*sub a b x) = x
  have t : sub c e (sub a b x) = x := by
    unfold c e
    exact sub_inverse a b x
  have h' : (h : RatFunc k) * sub c e u = 1 := Units.inv_val (onUnit c e u)
  rw [map_add,map_mul,t,mul_add,← add_assoc,neg_add_cancel,zero_add,← mul_assoc,h',one_mul]

/-- The four scalar parameters all have bounded arithmetic depth.
One need not bound the depth of the input x itself. -/
def small (w : k) (d : ℕ) (g : Equiv.Perm (RatFunc k)) : Prop :=
  ∃ (a : kˣ) (b : k) (u : (RatFunc k)ˣ) (v : RatFunc k),
    RatFunc.C (a:k) ∈ opSet w d ∧ RatFunc.C b ∈ opSet w d ∧
    (u : RatFunc k) ∈ opSet w d ∧ v ∈ opSet w d ∧
    ∀ x, g x = v + (u : RatFunc k) * sub a b x

variable {w : k} {d e n : ℕ} {g h : Equiv.Perm (RatFunc k)}
variable {a : kˣ} {b : k} {u : (RatFunc k)ˣ} {v : RatFunc k}

theorem small_motion (ha : RatFunc.C (a:k) ∈ opSet w d) (hb : RatFunc.C b ∈ opSet w d)
    (hu : (u : RatFunc k) ∈ opSet w d) (hv : v ∈ opSet w d) :
    small w d (motion a b u v) :=
  ⟨a,b,u,v,ha,hb,hu,hv,fun _ => rfl⟩

theorem small.represent (hg : small w d g) :
    ∃ (a : kˣ) (b : k) (u : (RatFunc k)ˣ) (v : RatFunc k),
      RatFunc.C (a:k) ∈ opSet w d ∧ RatFunc.C b ∈ opSet w d ∧
      (u : RatFunc k) ∈ opSet w d ∧ v ∈ opSet w d ∧ g = motion a b u v := by
  obtain ⟨a,b,u,v,ha,hb,hu,hv,f⟩ := hg
  exact ⟨a,b,u,v,ha,hb,hu,hv,Equiv.Perm.ext f⟩

theorem small.mono (hg : small w d g) (hde : d ≤ e) : small w e g := by
  obtain ⟨a,b,u,v,ha,hb,hu,hv,hg⟩ := hg
  exact ⟨a,b,u,v,opSet_mono _ hde ha,opSet_mono _ hde hb,
    opSet_mono _ hde hu,opSet_mono _ hde hv,hg⟩

theorem small.one (w : k) (d : ℕ) : small w d 1 := by
  refine ⟨1,0,1,0,?_,?_,opSet_one _ _,opSet_zero _ _,?_⟩
  · rw [Units.val_one,map_one]; exact opSet_one _ _
  · rw [map_zero]; exact opSet_zero _ _
  · intro x; simp

theorem small_translation (hv : v ∈ opSet w d) : small w d (translation v) := by
  refine ⟨1,0,1,v,?_,?_,opSet_one _ _,hv,?_⟩
  · rw [Units.val_one,map_one]; exact opSet_one _ _
  · rw [map_zero]; exact opSet_zero _ _
  · intro x; simp

theorem small_scale (hu : (u : RatFunc k) ∈ opSet w d) : small w d (scale u) := by
  refine ⟨1,0,u,0,?_,?_,hu,opSet_zero _ _,?_⟩
  · rw [Units.val_one,map_one]; exact opSet_one _ _
  · rw [map_zero]; exact opSet_zero _ _
  · intro x; simp

theorem small_baseShift (hb : RatFunc.C b ∈ opSet w d) : small w d (baseShift b) := by
  refine ⟨1,b,1,0,?_,hb,opSet_one _ _,opSet_zero _ _,?_⟩
  · rw [Units.val_one,map_one]; exact opSet_one _ _
  · intro x; simp

theorem small_baseScale (ha : RatFunc.C (a:k) ∈ opSet w d) : small w d (baseScale a) := by
  refine ⟨a,0,1,0,ha,?_,opSet_one _ _,opSet_zero _ _,?_⟩
  · rw [map_zero]; exact opSet_zero _ _
  · intro x; simp

#print axioms motion_mul
#print axioms motion_inv
#print axioms small.one
#print axioms small.represent

end ConcreteF.Motions
