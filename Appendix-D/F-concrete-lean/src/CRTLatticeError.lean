import CRTLatticeScale

/-! # Coordinate errors for the two equivariant partitions -/
open scoped Classical NumberField
open NumberField RationalSections
open RationalSections.Localization (placeMap)
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1050000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {M N : ℕ}

/-- Radius after undoing the cell dilation in a single complex place. -/
def archError (M N : ℕ) (h : Idele P) (v : InfinitePlace Ground) :=
  ‖(h⁻¹).val.1 v‖ * ((dimD:ℝ)*((M:ℝ)/N))

/-- Radius after undoing the cell dilation in a single finite place. -/
def finiteError (M : ℕ) (h : Idele P) (v : ↥P) :=
  ‖(h⁻¹).val.2 v‖ * valAt v.val M

theorem r_diff (hm : 0 < M) (hn : 0 < N) (h : Idele P) (x : Space P) :
    x - j N h (r hm hn h x) =
      h⁻¹ • (h • x - diagonal P N (fullRound P hm hn (h • x))) := by
  rw [smul_sub,inv_smul_smul,j_apply,r]

theorem r_arch (hm : 0 < M) (hn : 0 < N) (h : Idele P) (x : Space P)
    (v : InfinitePlace Ground) :
    ‖x.1 v - (j N h (r hm hn h x)).1 v‖ ≤ archError M N h v := by
  change ‖(x - j N h (r hm hn h x)).1 v‖ ≤ _
  rw [r_diff,scale_mul,Prod.fst_mul,Pi.mul_apply,Prod.fst_sub,Pi.sub_apply,
    diagonal_arch,norm_mul]
  exact mul_le_mul_of_nonneg_left (fullRound_arch_error hm hn _ v) (norm_nonneg _)

theorem r_fin (hm : 0 < M) (hn : 0 < N) (h : Idele P) (x : Space P) (v : ↥P) :
    ‖x.2 v - (j N h (r hm hn h x)).2 v‖ ≤ finiteError M h v := by
  change ‖(x - j N h (r hm hn h x)).2 v‖ ≤ _
  rw [r_diff,scale_mul,Prod.snd_mul,Pi.mul_apply,Prod.snd_sub,Pi.sub_apply,
    diagonal_finite,norm_mul]
  exact mul_le_mul_of_nonneg_left (fullRound_finite_error hm hn _ v) (norm_nonneg _)

theorem inv_principal_action {a : Ground} (ha : a ≠ 0) (x : Space P) :
    (principal P ha)⁻¹ • x = stretch P a⁻¹ x := rfl

theorem j_adjust (N : ℕ) (h : Idele P) {a : Ground} (ha : a ≠ 0) (x : Ground) :
    j N h (a⁻¹ * x) = j N (h * principal P ha) x := by
  rw [j_apply, j_apply, mul_inv_rev, mul_smul, inv_principal_action, stretch_smul,
    stretch_diagonal]

theorem j_resc (hm : 0 < M) (hn : 0 < N) (h : Idele P)
    {a : Ground} (ha : a ≠ 0) (x : Space P) :
    j N h (rescRound hm hn h a x) =
    j N (h * principal P ha) (r hm hn (h * principal P ha) x) := by
  rw [rescRound, r_stretch hm hn h ha, j_adjust _ _ ha]

theorem resc_arch (hm : 0 < M) (hn : 0 < N) (h : Idele P)
    {a : Ground} (ha : a ≠ 0) (x : Space P) (v : InfinitePlace Ground) :
    ‖x.1 v - (j N h (rescRound hm hn h a x)).1 v‖ ≤
      archError M N (h * principal P ha) v := by
  rw [j_resc hm hn h ha]
  exact r_arch _ _ _ _ _

theorem resc_fin (hm : 0 < M) (hn : 0 < N) (h : Idele P)
    {a : Ground} (ha : a ≠ 0) (x : Space P) (v : ↥P) :
    ‖x.2 v - (j N h (rescRound hm hn h a x)).2 v‖ ≤
      finiteError M (h * principal P ha) v := by
  rw [j_resc hm hn h ha]
  exact r_fin _ _ _ _ _

#print axioms r_arch
#print axioms r_fin
#print axioms resc_arch
#print axioms resc_fin
end ConcreteF.CRT.Lattice
