import RayInitialControl
import RayPatternLaw
import RayLawOperations
import RayMatrixChange

/-! The two exceptional tests for the third direction in Note D, §6. -/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
open ConcreteF.RayMatrix (Scale UnitBound Flat smoothed avg_square avg_diff)
open ConcreteF.RayPattern (axis point hits fd Eligible step_to_point)
noncomputable section
namespace ConcreteF.RayInitial
variable {J k : Type*} [Field k] [Fintype J]
    {μ : J → ℝ} {H R Q B Y Z : Law k} {E : J → Prop}
    {δ η ε : ℝ} {c i : k}

def recip (Y : Law k) {i : k} (hi : i ≠ 0) : Law k :=
  Y.map (fun r => i/r) (fun _ hr => div_ne_zero hi (Y.nz _ hr))

theorem recip_scale {r : k} (hy : Scale Y ε r⁻¹)
    (hi : i ≠ 0) : Scale (recip Y hi) ε r := by
  intro f b
  simp only [recip,Law.map_avg]
  have e := hy (fun x => f (i/x)) (fun _ => b _)
  convert e using 3
  apply Y.congr
  intro x _
  congr 1
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem flat_close {f : k → ℝ} {x : ℝ}
    (dp : 0 < δ) (b : UnitBound f) (test : Flat B R f x δ)
    (mul : ∀ r ∈ R.support, Scale B ε r) : |B.avg f - x| ≤ δ+ε := by
  have j := (avg_square B (fun w => smoothed R f w - x)).trans test
  rw [B.avg_sub,B.avg_const] at j
  have a : |B.avg (smoothed R f)-x| ≤ δ :=
    le_of_sq_le_sq (by rw [sq_abs]; exact j) dp.le
  have v : |B.avg (smoothed R f)-B.avg f| ≤ ε := by
    unfold smoothed
    rw [B.swap R (fun w r => f (r*w))]
    have h := avg_diff R (a:=fun r => B.avg (fun w => f (r*w)))
      (b:=fun _ => B.avg f) (fun r hr => mul r hr f b)
    rwa [R.avg_const] at h
  rw [abs_le] at a v ⊢
  constructor <;> linarith

def indicator (χ : RatFunc k → Fin 4) (d : k) (b : Fin 4) (s : k) :=
  flag (χ (RatFunc.C s*axis d) = b)

theorem after_both {χ : RatFunc k → Fin 4} {h : k} {I : Finset k}
    (hi : i ≠ 0) (mem : i ∈ I)
    (dp : 0 < δ) (fine : δ+ε ≤ η)
    (ym : ∀ r ∈ R.support, Scale Y ε r⁻¹)
    (zm : ∀ r ∈ R.support, Scale Z ε r)
    (lo : 4*η ≤ profile Q (indicator χ (c-1/i) 3) h)
    (up : profile Q (indicator χ (c-1/i) 3) h ≤ 1-4*η)
    (fy : Flat (recip Y hi) R (fd χ h c i) (profile Q (indicator χ (c-1/i) 3) h) δ)
    (fz : Flat Z R (fd χ h c i) (profile Q (indicator χ (c-1/i) 3) h) δ) :
    Eligible χ h c Y Z η I i := by
  have b : UnitBound (fd χ h c i) := test_unit _
  have y := (abs_le.mp (flat_close dp b fy
    (fun r hr => recip_scale (ym r hr) hi))).1
  have z := (abs_le.mp (flat_close dp b fz zm)).2
  refine ⟨mem,hi,?_,by linarith⟩
  have e : Y.avg (fun r => flag (hits χ h c i r)) = (recip Y hi).avg (fd χ h c i) := by
    rw [recip,Law.map_avg]
    apply Y.congr
    intro r hr
    rw [hits,flag_and,flag_true (Y.nz r hr),one_mul,step_to_point h c hi,fd]
  rw [e]
  linarith

theorem exception {χ : J → RatFunc k → Fin 4} {I : Finset k} {A : Finset k}
    (nn : ∀ j, 0 ≤ μ j) (hi : i ≠ 0) (mem : i ∈ I)
    (dp : 0 < δ) (fine : δ+ε ≤ η) (tiny : 10*δ^6 ≤ δ)
    (ym : ∀ r ∈ R.support, Scale Y ε r⁻¹)
    (zm : ∀ r ∈ R.support, Scale Z ε r)
    (cy : Control μ H R Q (recip Y hi) E (fun j => indicator (χ j) (c-1/i) 3) δ)
    (cz : Control μ H R Q Z E (fun j => indicator (χ j) (c-1/i) 3) δ) :
    mass (RayCount.joint μ H.p) (fun j => E j.1 ∧
      rich A Q η 3 j.2.val (fun t => χ j.1 (RatFunc.C t * axis (c-1/i))) ∧
      ¬ Eligible (χ j.1) j.2.val c Y Z η I i) ≤ δ := by
  let m := RayCount.joint_nn μ H.p nn H.law.nn
  refine le_trans (mass_mono m ?_) ((mass_union_le m _ _).trans
    ((add_le_add (cy.fail nn dp) (cz.fail nn dp)).trans (by linarith)))
  rintro j ⟨h,r,n⟩
  by_cases fy : Flat (recip Y hi) R (fd (χ j.1) j.2.val c i)
      (profile Q (indicator (χ j.1) (c-1/i) 3) j.2.val) δ
  · exact .inr ⟨h,fun fz => n (after_both hi mem dp fine ym zm r.2.1 r.2.2 fy fz)⟩
  · exact .inl ⟨h,fy⟩

#print axioms exception
end ConcreteF.RayInitial
