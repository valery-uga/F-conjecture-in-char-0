import TagRowSetup

/-! A common row center at both choices of side. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (atCore moveConst extMul extMul_mem add_mono)
open RationalSections.Localization (placeNorm)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {b d n s : ℕ} {η : ℝ} {f : ↥(sites s) → T.Point → ℝ}

theorem center_change (r : Groundˣ) :
    rowOp 0 0 r = moveConst (r.val-1) * baseShift (1-r.val) * rowOp (-1) 1 r := by
  rw [←TriEnergy.Pencil.rowShift_const,←TriEnergy.Pencil.rowShift_base]
  simp only [rowShift,rowOp,rowMap_mul,Units.val_one,one_mul]
  congr 1 <;> ring

def centered (s b d : ℕ) (v : ↥(sites s)) :=
  shiftTests s b d v ∪ extMul (rowOp 0 0) {v.val} (b:ℝ)⁻¹ d

theorem shift_pair {v : ↥(sites s)} (dep : d+1 ≤ n)
    (r : Groundˣ) (small : RatFunc.C r.val ∈ opSet omegaK d)
    (close : Signed.window {v.val} (b:ℝ)⁻¹ (r.val-1)) :
    moveConst (r.val-1) ∈ shiftTests s b n v ∧ baseShift (1-r.val) ∈ shiftTests s b n v := by
  constructor
  · apply Finset.mem_union_left
    refine (placeShifts_mem _ _).mpr ⟨r.val-1,?_,close,rfl⟩
    rw [map_sub,map_one]
    exact opSet_mono _ dep (opSet_sub small (opSet_one _ _))
  apply Finset.mem_union_right
  refine (placeShifts_mem _ _).mpr ⟨1-r.val,?_,?_,rfl⟩
  · rw [map_sub,map_one]
    exact opSet_mono _ dep (opSet_sub (opSet_one _ _) small)
  intro j hj
  rw [←neg_sub, map_neg_eq_map]
  exact close j hj

theorem center_family (big : primeP ≤ s) (low : E s ≤ b) (dep : d+1 ≤ n)
    (i : Fin 2) (hn : 0 ≤ η) (fam : Positive.Family T f (rowTests s b n i) η) :
    Positive.Family T f (centered s b d) (4*η) := by
  have p := primeP_prime.pos.trans_le (big.trans ((E.grows _).trans low))
  have wd := WordEst.inv_mono (show 100 ≤ cutDenom s from
    (precision_lower big).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)))
    ((cutDenom_paid big).trans low)
  have dn : d ≤ n := by omega
  have first (v : ↥(sites s)) : shiftTests s b d v ⊆ rowTests s b n i v :=
    (Finset.union_subset_union (add_mono _ _ dn p le_rfl)
      (add_mono _ _ dn p le_rfl)).trans Finset.subset_union_left
  have left := Positive.Family.relax T fam hn le_rfl first
  have rr : Positive.Family T f (fun v : ↥(sites s) =>
      extMul (rowOp 0 0) {v.val} (b:ℝ)⁻¹ d) (3*η) := by
    obtain ⟨e,he,dr⟩ := fam.motion
    refine ⟨fam.finite,fam.pos,fam.size,fun v => 3*|e v|,?_,?_⟩
    · simp only [mul_pow,sq_abs,←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
    intro v z hz
    obtain ⟨r,short,close,rfl⟩ := extMul_mem.mp hz
    have main := dr v _ (Finset.mem_union_right _ (Signed.extMul_mem.mpr
      ⟨r,opSet_mono _ dn short,fun j h => (close j h).trans wd,rfl⟩))
    obtain ⟨a,c⟩ := shift_pair (v:=v) dep r short close
    have A := dr v _ (Finset.mem_union_left _ a)
    have B := dr v _ (Finset.mem_union_left _ c)
    fin_cases i
    · exact main.trans ((le_abs_self _).trans (by linarith only [abs_nonneg (e v)]))
    rw [center_change]
    refine (shift_product_drift T (fam.finite v) _ _).trans ?_
    have pair := (shift_product_drift T (fam.finite v) _ _).trans (add_le_add A B)
    exact (add_le_add pair main).trans (by linarith only [le_abs_self (e v)])
  rw [show 4*η = η+3*η by ring]
  exact Matching.union_family T left rr hn (by positivity)

#print axioms center_family
end ConcreteF.Windows.Regular
