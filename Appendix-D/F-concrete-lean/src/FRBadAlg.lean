import FRBase

/-!
# The six parameters of the forbidden star

Write the four parameters of Note T §6 as ((s,t),(p,r)) with t = -ℓ.
This convention makes each of the affine mixing tests have positive
sign. All quotients below use inverses only on the unit domain.
-/

open scoped Classical
noncomputable section
namespace ConcreteF.Final.Star
open Ring (inverse)
variable {R : Type*} [CommRing R]

abbrev Quad (R : Type*) := (R × R) × (R × R)

variable (a : Quad R)

def s := a.1.1
def t := a.1.2
def p := a.2.1
def r := a.2.2
def m := s a + t a * p a
def n := s a + t a * r a

structure Domain : Prop where
  sU : IsUnit (s a)
  tU : IsUnit (t a)
  pU : IsUnit (p a)
  rU : IsUnit (r a)
  mU : IsUnit (m a)
  nU : IsUnit (n a)

def la := -(t a * r a) * inverse (s a)
def mu := -(t a * p a) * inverse (s a)
def sig := -s a * inverse (t a * p a * r a)
def tau := s a * inverse (m a * n a)
def rho := t a * p a * r a * inverse (m a * n a)
def coord : Quad R := ((tau a,rho a),(la a,mu a))

variable {a}
private theorem solve {x y : R} (hx : IsUnit x) (h : y*x = 1) : y = inverse x := by
  apply hx.mul_right_cancel
  exact h.trans (Ring.inverse_mul_cancel x hx).symm

namespace Domain
variable (ha : Domain a)
include ha

theorem sigU : IsUnit (sig a) :=
  ha.sU.neg.mul ((ha.tU.mul ha.pU).mul ha.rU).ringInverse

theorem tauU : IsUnit (tau a) := ha.sU.mul (ha.mU.mul ha.nU).ringInverse

theorem rhoU : IsUnit (rho a) :=
  ((ha.tU.mul ha.pU).mul ha.rU).mul (ha.mU.mul ha.nU).ringInverse

theorem la_s : la a * s a = -(t a * r a) := by
  rw [la, mul_assoc, Ring.inverse_mul_cancel _ ha.sU, mul_one]

theorem mu_s : mu a * s a = -(t a * p a) := by
  rw [mu, mul_assoc, Ring.inverse_mul_cancel _ ha.sU, mul_one]

theorem sig_tpr : sig a * (t a * p a * r a) = -s a := by
  rw [sig, mul_assoc, Ring.inverse_mul_cancel _ ((ha.tU.mul ha.pU).mul ha.rU), mul_one]

theorem tau_mn : tau a * (m a * n a) = s a := by
  rw [tau, mul_assoc, Ring.inverse_mul_cancel _ (ha.mU.mul ha.nU), mul_one]

theorem sig_rho : sig a * rho a = -tau a := by
  rw [rho, ← mul_assoc, ha.sig_tpr, neg_mul, tau]

theorem la_sig : la a * sig a = inverse (p a) := by
  apply solve ha.pU
  apply ha.sU.mul_right_cancel
  linear_combination (sig a * p a) * ha.la_s - ha.sig_tpr

theorem mu_sig : mu a * sig a = inverse (r a) := by
  apply solve ha.rU
  apply ha.sU.mul_right_cancel
  linear_combination (sig a * r a) * ha.mu_s - ha.sig_tpr

theorem la_tau : (1-la a) * tau a = inverse (m a) := by
  apply solve ha.mU
  apply ha.sU.mul_right_cancel
  have h : (1-la a) * s a = n a := by
    unfold n
    linear_combination -ha.la_s
  linear_combination (tau a * m a) * h + ha.tau_mn

theorem mu_tau : (1-mu a) * tau a = inverse (n a) := by
  apply solve ha.nU
  apply ha.sU.mul_right_cancel
  have h : (1-mu a) * s a = m a := by
    unfold m
    linear_combination -ha.mu_s
  linear_combination (tau a * n a) * h + ha.tau_mn

theorem coeff_u : la a * mu a * sig a = -(t a) * inverse (s a) := by
  apply ha.sU.mul_right_cancel
  rw [mul_assoc (-t a), Ring.inverse_mul_cancel _ ha.sU, mul_one]
  calc
    _ = (la a * sig a) * (mu a * s a) := by ring
    _ = _ := by
      rw [ha.la_sig, ha.mu_s]
      linear_combination -t a * Ring.inverse_mul_cancel _ ha.pU

theorem coeff_v : (1-la a) * (1-mu a) * tau a = inverse (s a) := by
  apply solve ha.sU
  have h : (1-mu a) * s a = m a := by
    unfold m
    linear_combination -ha.mu_s
  calc
    _ = ((1-la a) * tau a) * ((1-mu a)*s a) := by ring
    _ = 1 := by rw [ha.la_tau, h, Ring.inverse_mul_cancel _ ha.mU]

theorem coeff_w (w : R) : (1-w * inverse (sig a)) * tau a = tau a + rho a * w := by
  apply ha.sigU.mul_left_cancel
  linear_combination -(w * tau a) * Ring.mul_inverse_cancel _ ha.sigU - w * ha.sig_rho

theorem unit_basis (i : R) {u v : Pt R} (b : basis u v) :
    basis (sig a • u) (tau a • (v + i • u)) := by
  have aux : det2 (sig a • u) (tau a • (v + i • u)) = sig a * tau a * det2 u v := by
    simp only [det2, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  rw [basis, aux]
  exact (ha.sigU.mul ha.tauU).mul b

theorem mixed (x u v : Pt R) (i : R) :
    x + (la a * mu a) • (sig a • u) +
      ((1-la a)*(1-mu a)) • (tau a • (v + i • u)) =
    linePt x (v + (i-t a) • u) (inverse (s a)) := by
  rw [← mul_smul, ← mul_smul, ha.coeff_u, ha.coeff_v, linePt]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring

/-- Recover the four sampled parameters from the two coefficients of the
last affine test, and the two transversal parameters. -/
theorem recover :
    let σ := -tau a * inverse (rho a)
    let S := inverse ((1-la a) * (1-mu a) * tau a)
    let P := inverse (la a * σ)
    let T := -(mu a * S) * inverse P
    let R' := inverse (mu a * σ)
    ((S,T),(P,R')) = a := by
  have hσ : -tau a * inverse (rho a) = sig a := by
    rw [← ha.sig_rho, mul_assoc, Ring.mul_inverse_cancel _ ha.rhoU, mul_one]
  have inv2 {b : R} (hb : IsUnit b) : inverse (inverse b) = b :=
    (solve hb.ringInverse (Ring.mul_inverse_cancel _ hb)).symm
  dsimp only
  rw [hσ, ha.la_sig, ha.mu_sig, ha.coeff_v, inv2 ha.pU, inv2 ha.sU, inv2 ha.rU,
    ha.mu_s, neg_neg, mul_assoc, Ring.mul_inverse_cancel _ ha.pU, mul_one]
  rfl
end Domain

def undo (y : Quad R) : Quad R :=
  let σ := -y.1.1 * inverse y.1.2
  let S := inverse ((1-y.2.1) * (1-y.2.2) * y.1.1)
  let P := inverse (y.2.1 * σ)
  let T := -(y.2.2 * S) * inverse P
  let R' := inverse (y.2.2 * σ)
  ((S,T),(P,R'))

theorem coord_inj : Set.InjOn (coord (R := R)) {q | Domain q} := by
  intro a ha b hb e
  exact (show undo (coord a) = a from Domain.recover ha).symm.trans
    ((congrArg undo e).trans (show undo (coord b) = b from Domain.recover hb))

#print axioms coord_inj
#print axioms Domain.mixed
#print axioms Domain.unit_basis
end ConcreteF.Final.Star
