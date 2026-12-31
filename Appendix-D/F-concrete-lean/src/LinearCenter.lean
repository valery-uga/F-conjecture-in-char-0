import LinearPole

/-!
# The contraction center for a horizontal triangle with a linear side

If m(X)-m(0) has nonzero slope, multiplication by X in the chart
allows one base dilation to scale all constant translations in the
original coordinates. The center is a bounded scalar.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.Windows
open ConcreteF.SecondChart (timesX timesX_apply)
open ConcreteF.Oblique (act)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {m : Posn Ground} {d : ℕ} {a b : Ground} {s : Groundˣ} {u : (RatFunc Ground)ˣ}
    {p : RatFunc Ground}

def root (s : Groundˣ) (b a t : Ground) := b - s.val*t/a

theorem eigen (s : Groundˣ) (e a : Ground) (r : Groundˣ) :
    Child.base e r (C (s.val/a)/(X-C e)) = C r.val*(C (s.val/a)/(X-C e)) := by
  have non := PolePair.X_nonzero e
  have nr : C r.val ≠ 0 := (map_ne_zero _).mpr r.ne_zero
  rw [Child.base_apply,map_div₀,sub_const,map_sub (sub _ _),sub_const,sub_var]
  have h := Child.base_X e r
  rw [Child.base_apply,sub_var] at h
  rw [h,add_sub_cancel_left,map_inv₀]
  field_simp

theorem transport (s : Groundˣ) (u : (RatFunc Ground)ˣ) (b : Ground) (p : RatFunc Ground)
    (a t : Ground) (na : a ≠ 0)
    (w : u.val * sub s b X = lin a t) (q : Ground) (R : RatFunc Ground) :
    (motion s b u p * timesX : Posn Ground) (R+C q*(C (s.val/a)/(X-C (root s b a t)))) =
      Signed.moveConst q ((motion s b u p * timesX : Posn Ground) R) := by
  have n : C a ≠ 0 := (map_ne_zero _).mpr na
  have rel : sub s b (X-C (root s b a t)) = C (s.val/a)*(u.val * sub s b X) := by
    rw [w,map_sub (sub _ _),sub_const,sub_var,root,lin,map_sub,map_div₀,map_mul,map_div₀]
    field_simp
    ring
  have non : u.val * sub s b X ≠ 0 := mul_ne_zero u.ne_zero ((map_ne_zero _).mpr RatFunc.X_ne_zero)
  have nr : C (s.val/a) ≠ 0 := (map_ne_zero _).mpr (div_ne_zero s.ne_zero na)
  simp only [Equiv.Perm.mul_apply,timesX_apply,motion_apply,map_mul (sub _ _),
    map_add (sub _ _),sub_const,map_div₀ (sub _ _),rel,Signed.moveConst,translation_apply]
  have e : C (s.val/a) / (C (s.val/a) * (u.val * sub s b X)) =
      1/(u.val * sub s b X) := by
    simpa only [mul_one] using mul_div_mul_left (1:RatFunc Ground) (u.val * sub s b X) nr
  rw [e,←mul_assoc u.val,←mul_assoc u.val (sub s b X) (sub s b R),mul_add,
    mul_left_comm (u.val * sub s b X) (C q),mul_one_div_cancel non]
  ring

theorem contract {t : Ground} (na : a ≠ 0) (w : u.val * sub s b X = lin a t) :
    Signed.Scales Signed.moveConst (act (motion s b u p) (root s b a t)) := by
  refine ⟨by ext1 R; simp [Signed.moveConst],?_,?_⟩
  · intro r z
    rw [Signed.moveConst,map_add,translation_add]
    rfl
  intro r q
  let M : Posn Ground := motion s b u p*timesX
  let e := root s b a t
  let V := C (s.val/a)/(X-C e)
  have move (q : Ground) (R) : Signed.moveConst q (M R) = M (R+C q*V) :=
    (transport s u b p a t na w q R).symm
  have turn (R) : act (motion s b u p) e r (M R) = M (Child.base e r R) := by
    change (M*Child.base e r*M⁻¹) (M R) = _
    rw [Equiv.Perm.mul_apply,show M⁻¹ (M R) = R from M.symm_apply_apply _,Equiv.Perm.mul_apply]
  ext1 z
  obtain ⟨R,rfl⟩ := M.surjective z
  change act (motion s b u p) e r (Signed.moveConst q (M R)) =
    Signed.moveConst (r.val*q) (act (motion s b u p) e r (M R))
  rw [move,turn,turn,move]
  have h : Child.base e r V = C r.val*V := eigen s e a r
  simp only [Child.base_apply,map_add,map_mul,sub_const] at h ⊢
  rw [h]
  congr 1
  ring

#print axioms contract
end ConcreteF.LinearChild
