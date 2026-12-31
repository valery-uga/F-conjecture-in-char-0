import TagPairReady

/-! Each square direction admits a contracting dilation in the row group. -/
open scoped Classical
open RationalSections.LabelHeight (sub sub_const sub_var)
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Signed (moveConst extMul extMul_mem)
open RatFunc (C X)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1150000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def squareMove (z : Ground) := Row.motion ((X-C z)^2)
def squareScale (z : Ground) (r : Groundˣ) := rowOp (-z) 0 r⁻¹

theorem square_scales (z : Ground) : Signed.Scales (squareMove z) (squareScale z) := by
  refine ⟨Alignment.shift0 _,Row.motion_add _,?_⟩
  intro r a
  ext1 y
  simp only [squareMove,squareScale,rowOp,rowMap,Equiv.Perm.mul_apply,
    Row.motion,translation_apply,motion_apply,Units.val_mk0,Units.val_inv_eq_inv_val,
    inv_inv,map_add,map_sub,map_mul,map_pow,map_zero,map_one,map_inv₀,map_div₀,map_neg,
    sub_const,sub_var]
  have ne := (map_ne_zero C).mpr r.ne_zero
  field_simp
  ring

theorem square_comm (z a b : Ground) : Commute (moveConst a) (squareMove z b) := by
  ext1 y
  simp only [Equiv.Perm.mul_apply,moveConst,squareMove,Row.motion,translation_apply]
  ring

theorem scale_inv (z : Ground) (r : Groundˣ) : squareScale z r = (rowOp (-z) 0 r)⁻¹ := by
  rw [squareScale,eq_inv_iff_mul_eq_one,←rowOp_mul,inv_mul_cancel,rowOp_one]

theorem row_from_center (z : Ground) (r : Groundˣ) :
    rowOp (-z) 0 r = baseShift ((r.val-1)*z) * rowOp 0 0 r := by
  rw [←TriEnergy.Pencil.rowShift_base]
  simp only [rowShift,rowOp,rowMap_mul,Units.val_one,one_mul]
  congr 1 <;> ring

variable {T : Table Ground} {d b n s : ℕ} {η : ℝ} {f : ↥(sites s) → T.Point → ℝ}
theorem square_family (big : primeP ≤ d) (lo : d+5 ≤ b) (late : b ≤ n)
    {z : Ground} (hz : C z ∈ opSet omegaK (d+4))
    (fam : Positive.Family T f (centered s b (n+2)) η) :
    Positive.Family T f (fun v : ↥(sites s) => extMul (squareScale z) {v.val} (E b:ℝ)⁻¹ n) (2*η) := by
  have bp := primeP_prime.pos.trans_le (big.trans ((Nat.le_add_right _ _).trans lo))
  have shrink := TriEnergy.Pencil.shrink_paid big lo bp le_rfl (le_refl ((b:ℝ)⁻¹))
  obtain ⟨e,he,dr⟩ := fam.motion
  refine ⟨fam.finite,fam.pos,fam.size,fun i => 2*e i,?_,?_⟩
  · simp only [mul_pow,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  intro i v hv
  obtain ⟨r,short,w,rfl⟩ := extMul_mem.mp hv
  have near : r.val-1 ∈ Signed.addWin {i.val} (TriEnergy.Pencil.shrink d (b:ℝ)⁻¹) (n+1) :=
    Signed.mem_addWin.mpr ⟨by rw [map_sub,map_one]; exact opSet_sub short (opSet_one _ _),
      fun a ha => (w a ha).trans shrink⟩
  have a := Signed.mem_addWin.mp (TriEnergy.Pencil.shift_parameter big (by omega) hz near)
  have t := dr i _ (Finset.mem_union_left _ (Finset.mem_union_right _
    ((placeShifts_mem _ _).mpr ⟨_,a.1,a.2,rfl⟩)))
  have m := dr i _ (Finset.mem_union_right _ (extMul_mem.mpr
    ⟨r,opSet_mono _ (by omega) short,fun v hv => (w v hv).trans
      (WordEst.inv_mono (by have := p100 big; omega) (E.grows _)),rfl⟩))
  rw [scale_inv,rootNorm_inv_sub,row_from_center]
  change _ ≤ 2*e i
  rw [two_mul]
  exact (shift_product_drift T (fam.finite i) _ _).trans (add_le_add t m)

#print axioms square_scales
#print axioms square_family
end ConcreteF.Windows.Regular
