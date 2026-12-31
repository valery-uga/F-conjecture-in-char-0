import TagScalarJoin

/-! Transfer the centered row estimates to all bounded centers. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (moveConst add_mono extMul extMul_mem mem_addWin)
open RatFunc (C)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

theorem row_center (m c : Ground) (r : Groundˣ) :
    rowOp m c r = moveConst ((1-r.val)*c) * baseShift ((1-r.val)*m) * rowOp 0 0 r := by
  rw [←TriEnergy.Pencil.rowShift_const,←TriEnergy.Pencil.rowShift_base]
  simp only [rowShift,rowOp,rowMap_mul,Units.val_one,one_mul,mul_zero,add_zero,zero_add,mul_one]

variable {T : Table Ground} {s d n b : ℕ} {η : ℝ} {f : ↥(sites s) → T.Point → ℝ}

theorem change_center (big : primeP ≤ d) (lo : d+5 ≤ b) (late : b ≤ n)
    {m c : Ground} (hm : C m ∈ opSet omegaK (d+4)) (hc : C c ∈ opSet omegaK (d+4))
    (fam : Family T f (centered s b (n+2)) η) :
    Family T f (scalarsAt (rowOp m c) s (E b) n) (3*η) := by
  have bp := primeP_prime.pos.trans_le (big.trans ((Nat.le_add_right _ _).trans lo))
  have shrink := TriEnergy.Pencil.shrink_paid big lo bp le_rfl (le_refl ((b:ℝ)⁻¹))
  obtain ⟨e,he,dr⟩ := fam.motion
  refine ⟨fam.finite,fam.pos,fam.size,fun i => 3*e i,?_,?_⟩
  · simp only [mul_pow,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  intro i v hv
  obtain ⟨r,short,w,rfl⟩ := extMul_mem.mp hv
  have near : 1-r.val ∈ Signed.addWin {i.val} (TriEnergy.Pencil.shrink d (b:ℝ)⁻¹) (n+1) := by
    refine mem_addWin.mpr ⟨?_,?_⟩
    · rw [map_sub,map_one]
      exact opSet_sub (opSet_one _ _) short
    intro a h
    rw [←neg_sub, map_neg_eq_map]
    exact (w a h).trans shrink
  have a := mem_addWin.mp (TriEnergy.Pencil.shift_parameter big (by omega) hm near)
  have z := mem_addWin.mp (TriEnergy.Pencil.shift_parameter big (by omega) hc near)
  have A := dr i _ (Finset.mem_union_left _ (Finset.mem_union_left _
    ((placeShifts_mem _ _).mpr ⟨_,z.1,z.2,rfl⟩)))
  have B := dr i _ (Finset.mem_union_left _ (Finset.mem_union_right _
    ((placeShifts_mem _ _).mpr ⟨_,a.1,a.2,rfl⟩)))
  have D := dr i _ (Finset.mem_union_right _ (extMul_mem.mpr
    ⟨r,opSet_mono _ (by omega) short,fun v hv => (w v hv).trans
      (WordEst.inv_mono (by have := p100 big; omega) (E.grows _)),rfl⟩))
  rw [row_center]
  have pair := (shift_product_drift T (fam.finite i) _ _).trans (add_le_add A B)
  exact (shift_product_drift T (fam.finite i) _ _).trans ((add_le_add pair D).trans_eq (by ring))

#print axioms change_center
end ConcreteF.Windows.Regular
