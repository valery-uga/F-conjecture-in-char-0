import GroupPrices

/-! Conjugation of the polynomial translation group. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.LabelHeight (sub sub_const sub_var)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
variable {K : ExplicitCurve.Size}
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
open ConcreteF.TriEnergy.Signed (ground_at)
variable [Fintype I] {t r j : ℕ} {τ δ η : ℝ} {T : Table Ground}
    {f h : I → T.Point → ℝ}

theorem quadratic_join (big : primeP ≤ t) (late : E t ≤ r)
    (ht : loss t ≤ τ) (ht1 : τ ≤ 1)
    (hd : loss t ≤ δ) (hd1 : δ ≤ 1) (he : loss t ≤ η)
    (hy : Bdd omegaK r y) (hm : C (sideM y z) ∈ opSet omegaK r)
    (hf : Family T f (fun i => affineOps y z (D i) (rise K (j+9) r) (r:ℝ)⁻¹) (loss (E t)))
    (hg : Family T h (fun i => polySet (D i) (rise K (j+9) r) (r:ℝ)⁻¹) (loss (E t))) :
    ∃ b : I → T.Point → ℝ, Family T b (fun i => tests false false (D i)
      (rise K j (E (E (E r)))) (E (E (E r)):ℝ)⁻¹) (4*η) ∧
      (∑ i, mass T.wt (clipEvent T (f i) (h i) (b i) τ (clipSize τ δ))) ≤ δ/16 := by
  let w := E (E r)
  have hi := big.trans ((E.grows _).trans late)
  have rw' : r ≤ w := (E.grows _).trans (E.grows _)
  have hw := hi.trans rw'
  obtain ⟨pr,price⟩ := normal_price hi
  obtain ⟨dep,mid,up⟩ := join_price (K:=K) (j:=j) hi
  have pos := (LinearChild.pos (big.trans (E.grows _))).le
  have lo : (w:ℝ)⁻¹ ≤ 1/2 := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast primeP_prime.two_le.trans hw)
  have small := WordEst.inv_mono (Regular.p100 hi) rw'
  have cost : rise K (j+3) w ≤ rise K (j+9) r := (Nat.le_add_right _ 3).trans (mid.trans up)
  let Z := fun i => affineOps y z (D i) (rise K (j+3) w) (w:ℝ)⁻¹
  have first : Family T f Z (loss (E t)) :=
    Family.relax T hf pos le_rfl (fun _ => affine_narrow cost small)
  have norm (i) (g) (mg : g ∈ Z i) : Normalizes (D i) (rise K (j+4) w) g := by
    have l := ground_at hi hm (D i)
    have charge := (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2*(w:ℝ)⁻¹)).trans pr
    exact (affine_normal mg lo (opSet_mono _ (rw'.trans ((rise K (j+3)).grows _)) hm) charge).mono mid
  obtain ⟨b,hb,miss⟩ := join_poly (j:=j+4) big late ht ht1 hd hd1 he first hg norm
  have more : Family T b (fun i => allOps y z (D i) (rise K (j+3) w) (w:ℝ)⁻¹) η := by
    refine Family.relax T hb ((LinearChild.pos big).le.trans he) le_rfl ?_
    intro i
    exact Finset.union_subset_union (Finset.image_mono _
      (box_mono (rise_order K (by omega : j+3 ≤ j+4) _) le_rfl)) (Finset.Subset.refl _)
  have rd := rw'.trans ((E.grows _).trans ((rise K j).grows _))
  exact ⟨b,group_family more (hy.mono rd) (opSet_mono _ rd hm)
    ((WordEst.inv_mono (Regular.p100 hw) (E.grows _)).trans lo) dep
    (fun i => ground_at hi hy.1 _) (fun i => ground_at hi hy.2 _) (fun i => ground_at hi hm _) price,miss⟩

#print axioms quadratic_join
end ConcreteF.Windows.Observe
