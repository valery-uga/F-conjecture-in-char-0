import GroupShared

/-! A full horizontal row family gives the translations of the base
centered on any named affine label. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.TriEnergy.Positive (Family pad)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.CRT
open RationalSections.Localization (placeNorm)
open RatFunc (C)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular (centered p100)
variable {s w r d n : ℕ} {T : Table Ground} {η : ℝ}
  {f : ↥(sites s) → T.Point → ℝ} {y : Pt Ground}

theorem small_mul (big : primeP ≤ w) (dep : E w ≤ r)
    {v : RationalSections.Localization.AllPlaces Ground} {t a : Ground}
    (ha : C a ∈ opSet omegaK w) (ht : placeNorm v t ≤ (r:ℝ)⁻¹) :
    placeNorm v (-(t*a)) ≤ (w:ℝ)⁻¹ := by
  have lo := primeP_prime.two_le.trans big
  have hp := primeP_prime.pos.trans_le big
  have rp := hp.trans_le ((E.grows _).trans dep)
  have pay : scalarBound w * w ≤ r :=
    (((scalarWithin big le_rfl).mul (Within.start lo le_rfl)).pay
      ((by decide : 2 ≤ 100).trans (p100 big))).trans dep
  rw [map_neg_eq_map,map_mul]
  refine (mul_le_mul ht (Signed.ground_at big ha v) ((placeNorm _).nonneg _) (by positivity)).trans ?_
  rw [mul_comm,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast pay

theorem base_family (big : primeP ≤ w) (sw : s ≤ w) (wr : E w ≤ r)
    (wd : w ≤ d) (dn : d+2 ≤ n) (hy : Bdd omegaK w y)
    (fam : Family T f (centered s w n) η) :
    Family T (Positive.pad (siteMap (sw.trans ((E.grows _).trans wr))) f)
      (fun i => axisSet (baseAt y) i.val d (r:ℝ)⁻¹) (2*η) := by
  let Y := fun i : ↥(sites s) => axisSet (baseAt y) i.val d (r:ℝ)⁻¹
  suffices Family T f Y (2*η) from this.pad_to _ (fun _ => Finset.Subset.refl _)
  obtain ⟨a,ha,dr⟩ := fam.motion
  refine ⟨fam.finite,fam.pos,fam.size,fun i => 2*a i,?_,?_⟩
  · simp only [mul_pow,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  intro i g hg
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨mem,win⟩ := Signed.mem_addWin.mp ht
  have c : C (-(t*y.1)) ∈ opSet omegaK n := by
    rw [map_neg,map_mul]
    exact opSet_mono _ dn (opSet_neg (opSet_mul mem (opSet_mono _ wd hy.1)))
  have v := dr i _ (Finset.mem_union_left _ (Finset.mem_union_left _
    ((placeShifts_mem _ _).mpr ⟨_,c,fun _ h => small_mul big wr hy.1 (win _ h),rfl⟩)))
  have b := dr i _ (Finset.mem_union_left _ (Finset.mem_union_right _
    ((placeShifts_mem _ _).mpr ⟨_,opSet_mono _ (by omega) mem,fun _ h =>
      (win _ h).trans (WordEst.inv_mono (p100 big) ((E.grows _).trans wr)),rfl⟩)))
  have eq : baseAt y t = Signed.moveConst (-(t*y.1))*baseShift t := by
    ext1 R
    exact baseAt_apply y t R
  simp only [eq,two_mul]
  exact (drift_mul (fam.finite i) _ _).trans (add_le_add v b)

#print axioms base_family
end ConcreteF.Windows.Observe
