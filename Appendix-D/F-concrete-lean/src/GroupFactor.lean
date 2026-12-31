import GroupOffset

/-! Conjugation of the polynomial translation group. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.LabelHeight (sub sub_const sub_var)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.JointWindow (Layers)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (clipSize)
open LinearChild (loss)
open ExplicitCurve (E)
variable {I : Type} {Y : I → Finset (Posn Ground)} {D : I → AllPlaces Ground}
variable {d : ℕ} {R : Ground → Posn Ground}
open ConcreteF.SecondChart
open ConcreteF.TwoCenter (dilation dilation_apply)
open Regular (parentRow)
open RationalSections.LabelHeight (sub_comp)
variable {y z : Pt Ground} {v : AllPlaces Ground} {ρ : ℝ} {g : Posn Ground}
variable {ε M : ℝ} {n : ℕ}

def allOps (y z : Pt Ground) (v : AllPlaces Ground) (n : ℕ) (ρ : ℝ) :=
  polySet v n ρ ∪ affineOps y z v n ρ

theorem factor_all (sm : small omegaK d g) (test : ChartMotion (placeNorm v) ε false false g)
    (hy : Bdd omegaK d y) (hm : C (sideM y z) ∈ opSet omegaK d)
    (lo : ε ≤ 1/2) (dep : d+d+22 ≤ n)
    (h1 : placeNorm v y.1 ≤ M) (h2 : placeNorm v y.2 ≤ M) (h3 : placeNorm v (sideM y z) ≤ M)
    (price : ε*(3+3*M) ≤ ρ) :
    ∃ a ∈ allOps y z v n ρ, ∃ b ∈ allOps y z v n ρ,
    ∃ c ∈ allOps y z v n ρ, ∃ e ∈ allOps y z v n ρ, g = a * (b*c*e) := by
  obtain ⟨a,b,s,p,q,r,rfl,_,_,ha,hb,hs,hp,hq,hr⟩ := test.data
  obtain ⟨ma,mb,ms,mm⟩ := params sm
  change C s.val ∈ opSet omegaK d at ms
  have nn := ((placeNorm v).nonneg _).trans hb
  have mn := ((placeNorm v).nonneg _).trans h3
  have low : 3*ε ≤ ρ := by nlinarith only [price,mul_nonneg nn mn]
  have up : ε*(1+3*M) ≤ ρ := by linarith only [price,nn]
  have mid : ε*(1+placeNorm v (sideM y z)) ≤ ρ := by
    nlinarith only [price,nn,mul_nonneg nn mn,mul_le_mul_of_nonneg_left h3 nn]
  have ll : ε ≤ 1 := by linarith only [lo]
  have step := (adjust_depth ma ms mb hy mm)
  rw [adjust_formula] at step
  obtain ⟨dp,dq,dr⟩ := extract step
  obtain ⟨yq,yr⟩ := adjust_size ll hs ha hb h1 h2 hq hr
  have bnd : adjustment y a s b (poly p q r) ∈ box false v n ρ :=
    mem_box.mpr ⟨_,_,_,adjust_formula _ _ _ _ _ _ _,by simp,opSet_mono _ dep dp,
      opSet_mono _ dep dq,opSet_mono _ dep dr,hp.trans (by linarith only [low,nn]),yq.trans up,yr.trans up⟩
  refine ⟨_,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,bnd,rfl⟩),
    dilation (sec y) (s*a),?_,parentRow y z a⁻¹,?_,
    baseAt y (b-(1-a.val)*(-sideM y z)),?_,?_⟩
  · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Signed.extMul_mem.mpr ⟨s*a,?_,?_,rfl⟩)))
    · rw [Units.val_mul,map_mul]; exact opSet_mono _ (by omega) (opSet_mul ms ma)
    intro l hl
    rw [Finset.mem_singleton.mp hl,Units.val_mul]
    exact (near_times _ hs ha ll).trans low
  · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Signed.extMul_mem.mpr ⟨a⁻¹,?_,?_,rfl⟩)))
    · rw [Units.val_inv_eq_inv_val,map_inv₀]; exact opSet_mono _ (by omega) (opSet_inv ma)
    intro l hl
    rw [Finset.mem_singleton.mp hl,Units.val_inv_eq_inv_val]
    exact (near_inv _ ha lo).trans (by linarith only [nn,low])
  · refine Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_,Signed.mem_addWin.mpr ⟨?_,?_⟩,rfl⟩))
    · rw [map_sub,map_mul,map_sub,map_one,map_neg]
      have t := opSet_mul (opSet_sub (opSet_one _ _) ma) (opSet_neg hm)
      exact opSet_mono _ (by omega : d+3 ≤ n) (opSet_sub (opSet_mono _ (by omega) mb) t)
    intro l hl
    rw [Finset.mem_singleton.mp hl]
    exact (near_center _ ha hb).trans mid
  ext1 F
  rw [Equiv.Perm.mul_apply,product_formula,translation_apply,motion_apply,Units.val_mk0,adjustment,map_sub]
  ring

#print axioms factor_all
end ConcreteF.Windows.Observe
