import TagAffine

/-! A single pair of axes gives all later linear directions on a smaller ball. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.TriEnergy.Signed (atCore)
open ExplicitCurve (H E P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 950000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {h : RatFunc Ground} {p x r d n u : ℕ} {η : ℝ}

theorem Affine.axis (a : Affine T p x r d η)
    (big : primeP ≤ u) (lo : u+6 ≤ r) (late : r ≤ n) (price : n+1 ≤ d)
    (linh : isSection h) (small : h ∈ opSet omegaK u) (nn : 0 ≤ η) :
    placed T h r n (E r) (2*η) a.f := by
  have bp := big.trans (Nat.le_succ u)
  have rp := primeP_prime.pos.trans_le (big.trans ((Nat.le_add_right _ _).trans lo))
  have shrink := TriEnergy.Pencil.shrink_paid bp (by omega : u+1+5 ≤ r) rp le_rfl (le_refl ((r:ℝ)⁻¹))
  obtain ⟨k,b,rfl⟩ := linh
  obtain ⟨mk,mb⟩ := Row.lin_depth small
  rw [two_mul]
  apply Matching.factor_family T a.linear a.const nn nn
  intro i y hy
  obtain ⟨q,mq,wq,rfl⟩ := (placeShifts_mem _ _).mp hy
  have close : q ∈ Signed.addWin {i.val} (TriEnergy.Pencil.shrink (u+1) (r:ℝ)⁻¹) n :=
    Signed.mem_addWin.mpr ⟨mq,fun z hz => (wq z hz).trans shrink⟩
  have l := Signed.mem_addWin.mp (TriEnergy.Pencil.shift_parameter bp (by omega) mk close)
  have c := Signed.mem_addWin.mp (TriEnergy.Pencil.shift_parameter bp (by omega) mb close)
  refine ⟨_,(placeShifts_mem _ _).mpr ⟨_,opSet_mono _ price l.1,l.2,rfl⟩,
    _,(placeShifts_mem _ _).mpr ⟨_,opSet_mono _ price c.1,c.2,rfl⟩,?_⟩
  rw [Row.motion,Row.motion,Row.motion,←translation_add,lin,map_mul,map_mul]
  congr 1
  ring

theorem Affine.reading (a : Affine T p x r (jump 25 r) (loss (jump 20 u)))
    (big : primeP ≤ u) (low : jump 20 u ≤ r)
    (linh : isSection h) (small : h ∈ opSet omegaK u) :
    placed T h (E r) (jump 13 (E r)) (E r) (loss (Initial.input u))
      (Positive.pad (siteMap (E.grows r)) a.f) := by
  have high := big.trans (((jump 20).grows _).trans low)
  have lo : u+6 ≤ r := (Nat.add_le_add le_rfl (by decide : 6 ≤ 9)).trans
    ((SecondChart.plus_nine (p100 big)).trans ((P_le_jump 20 _).trans low))
  have late := (E.grows r).trans ((jump 13).grows _)
  have n : jump 13 (E r) ≤ jump 14 r :=
    ((jump 13).mono (E_le_jump 0 r)).trans (jump_comp (by decide) (by decide))
  have price := (Nat.add_le_add n (by decide : 1 ≤ 9)).trans (RayStage.prep (p100 high) (by decide : 14 < 25))
  have pos := pos (big.trans ((jump 20).grows _))
  have u0 := big.trans ((jump 10).grows _)
  have pay := multiplied_inv u0 (primeP_prime.two_le.trans u0)
    ((P_le_jump 0 _).trans (jump_comp (by decide : 0 < 20) (by decide : 10 < 20)) : P (jump 10 u) ≤ jump 20 u)
  rw [Nat.cast_ofNat] at pay
  exact pad_move (E.grows r) (high.trans (E.grows _)) le_rfl le_rfl
    (mul_nonneg (by norm_num) pos.le) pay (a.axis big lo late price linh small pos.le)

#print axioms Affine.reading
end ConcreteF.Windows.Regular
