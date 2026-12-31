import CRTLatticeReady

/-!
# Lattice covariance under finite ideles and principal dilations

The action is coordinatewise multiplication. The two rounding maps compared
in the quadrature argument have a common translation group, with exactly
the same additive embedding of that group. The support condition on the
principal multiplier is only that it be a unit away from P.
-/
open scoped Classical NumberField
open NumberField RationalSections
open RationalSections.Localization (placeMap)
open ConcreteF.TriEnergy.Residual
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1100000
set_option maxRecDepth 3900
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

abbrev Idele (P : Finset Place) := (Space P)ˣ

def diagRing (P : Finset Place) : Ground →+* Space P :=
  (RingHom.pi (fun v : InfinitePlace Ground => v.embedding)).prod
    (RingHom.pi (fun v : ↥P => placeMap (.inr v.val)))

def stretch (P : Finset Place) (a : Ground) (x : Space P) : Space P :=
  diagRing P a * x

def principal (P : Finset Place) {a : Ground} (ha : a ≠ 0) : Idele P :=
  Units.map (diagRing P).toMonoidHom (Units.mk0 a ha)

variable {P : Finset Place} {M N : ℕ}

def scaleEquiv (h : Idele P) : Space P ≃+ Space P :=
  DistribMulAction.toAddEquiv _ h

theorem scaleEquiv_apply (h : Idele P) (x : Space P) :
    scaleEquiv h x = h • x := rfl

theorem scale_mul (h : Idele P) (x : Space P) : h • x = h.val * x := rfl

theorem scale_continuous (h : Idele P) : Continuous (fun x : Space P => h • x) :=
  (continuous_const (y := h.val)).mul continuous_id

theorem principal_apply {a : Ground} (ha : a ≠ 0) (x : Space P) :
    principal P ha • x = stretch P a x := rfl

theorem stretch_continuous (a : Ground) : Continuous (stretch P a) :=
  (continuous_const (y := diagRing P a)).mul continuous_id

theorem stretch_add (a : Ground) (x y : Space P) :
    stretch P a (x+y) = stretch P a x + stretch P a y := mul_add _ _ _

theorem stretch_smul (h : Idele P) (a : Ground) (x : Space P) :
    stretch P a (h • x) = h • stretch P a x :=
  mul_left_comm _ _ _

theorem stretch_diagonal (P : Finset Place) (N : ℕ) (a b : Ground) :
    stretch P a (diagonal P N b) = diagonal P N (a*b) := by
  apply Prod.ext
  · funext v
    change v.embedding a * (diagonal P N b).1 v = _
    rw [diagonal_arch,diagonal_arch,map_mul,mul_div_assoc]
  · funext v
    exact (map_mul (placeMap (.inr v.val)) a b).symm

def j (N : ℕ) (h : Idele P) : Ground →+ Space P :=
  (DistribSMul.toAddMonoidHom (Space P) h⁻¹).comp (diagonal P N)

theorem j_apply (N : ℕ) (h : Idele P) (x : Ground) :
    j N h x = h⁻¹ • diagonal P N x := rfl

theorem stretch_j (N : ℕ) (h : Idele P) (a b : Ground) :
    stretch P a (j N h b) = j N h (a*b) := by
  rw [j_apply,stretch_smul,stretch_diagonal,j_apply]

def r (hm : 0 < M) (hn : 0 < N) (h : Idele P) (x : Space P) :=
  fullRound P hm hn (h • x)

theorem r_mul (hm : 0 < M) (hn : 0 < N) (h g : Idele P) (x : Space P) :
    r hm hn (h*g) x = r hm hn h (g • x) := by
  rw [r,r,mul_smul]

theorem r_add (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M)
    (h : Idele P) (x : Space P) {b : Ground} (hb : IntegralAway P b) :
    r hm hn h (x + j N h b) = r hm hn h x + b := by
  rw [r,smul_add,j_apply,smul_inv_smul,fullRound_add hm hn suit _ hb,r]

def rescRound (hm : 0 < M) (hn : 0 < N) (h : Idele P) (a : Ground) (x : Space P) :=
  a⁻¹ * r hm hn h (stretch P a x)

def Supported (P : Finset Place) (a : Ground) := ∀ v ∉ P, valAt v a = 1

theorem supported_short {a : Ground} {t Q : ℕ} (ht : primeP ≤ t)
    (small : RatFunc.C a ∈ opSet omegaK t) (ha : a ≠ 0) (hq : scalarBound t ≤ Q) :
    Supported (below Q) a := by
  intro v out
  by_contra ne
  exact out (below_extends ((ground_support ht small ha ne).trans hq))

theorem resc_add (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M)
    (h : Idele P) {a : Ground} (ha : a ≠ 0) (support : Supported P a)
    (x : Space P) {b : Ground} (hb : IntegralAway P b) :
    rescRound hm hn h a (x + j N h b) = rescRound hm hn h a x + b := by
  have ab : IntegralAway P (a*b) := by
    intro v out
    rw [map_mul, support v out,one_mul]
    exact hb _ out
  rw [rescRound,stretch_add,stretch_j,r_add hm hn suit _ _ ab,mul_add,inv_mul_cancel_left₀ ha]
  rfl

section
variable [MeasurableSpace (Space P)] [BorelSpace (Space P)]

theorem r_cells (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M) (h : Idele P) :
    Cells (integers P).toAddSubgroup (j N h) (r hm hn h) := by
  refine ⟨fun i => ?_,fun x => (fullRound_spec hm hn (h • x)).1, fun x b hb =>
    r_add hm hn suit h x hb⟩
  exact (fiber_measurable P hm hn suit i).preimage (scale_continuous h).measurable

theorem resc_cells (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M)
    (h : Idele P) {a : Ground} (ha : a ≠ 0) (support : Supported P a) :
    Cells (integers P).toAddSubgroup (j N h) (rescRound hm hn h a) := by
  have rc := r_cells hm hn suit h
  refine ⟨?_,?_,fun x b hb => resc_add hm hn suit h ha support x hb⟩
  · intro i
    have eq : {x | rescRound hm hn h a x = i} =
        stretch P a ⁻¹' {x | r hm hn h x = a*i} := by
      ext x
      exact inv_mul_eq_iff_eq_mul₀ ha
    rw [eq]
    exact (rc.fibers _).preimage (stretch_continuous a).measurable
  · intro x
    have ia : a⁻¹ ∈ integers P := by
      rw [mem_integers]
      intro v out
      rw [map_inv₀, support v out, inv_one]
    exact (integers P).mul_mem ia (rc.mem (stretch P a x))

end
#print axioms r_cells
#print axioms resc_cells
end ConcreteF.CRT.Lattice
