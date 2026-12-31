import GroupScalarNear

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

def torus (y z : Pt Ground) (v : AllPlaces Ground) (d : ℕ) (ρ : ℝ) :=
  Signed.extMul (dilation (sec y)) {v} ρ d ∪ Signed.extMul (parentRow y z) {v} ρ d

theorem torus_scaled (small : ρ ≤ 1) (hg : g ∈ torus y z v d ρ) :
    Scaled (baseAt y) v d g := by
  rcases Finset.mem_union.mp hg with l|l
  · obtain ⟨r,_,_,rfl⟩ := Signed.extMul_mem.mp l
    exact ⟨1,by rw [map_one]; exact opSet_one _ _,by rw [map_one]; norm_num,
      fun t => by rw [one_mul]; exact baseAt_dilate y t r⟩
  obtain ⟨r,m,h,rfl⟩ := Signed.extMul_mem.mp l
  exact ⟨r.val,m,(near_two _ (h _ (Finset.mem_singleton_self _)) small).trans (by norm_num),
    fun t => baseAt_scale y _ _ t r⟩

theorem product_formula (y z : Pt Ground) (a r : Groundˣ) (b : Ground) (F : RatFunc Ground) :
    (dilation (sec y) (r*a) * parentRow y z a⁻¹ *
      baseAt y (b-(1-a.val)*(-sideM y z))) F =
      sec y + C r.val * sub a b (F-sec y) := by
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,dilation_apply,centered_parent,
    baseAt_pair,add_sub_cancel_left,add_sub_cancel_left,sub_comp,one_mul,
    Units.val_one,one_mul,inv_inv,add_sub_cancel,Units.val_mul,Units.val_inv_eq_inv_val,
    map_mul,map_inv₀,mul_assoc (C r.val),←mul_assoc (C a.val),
    mul_inv_cancel₀ ((map_ne_zero C).mpr a.ne_zero),one_mul]

theorem join_base {T : Table Ground} {f h : I → T.Point → ℝ} [Fintype I] {t r j : ℕ} {τ δ η : ℝ}
    (big : primeP ≤ t) (late : E t ≤ r)
    (ht : loss t ≤ τ) (ht1 : τ ≤ 1)
    (hd : loss t ≤ δ) (hd1 : δ ≤ 1) (he : loss t ≤ η)
    (hf : Family T f (fun i => torus y z (D i) (rise K j (E (E r))) (E (E r):ℝ)⁻¹) (loss (E t)))
    (hg : Family T h (fun i => axisSet (baseAt y) (D i) (rise K (j+5) r) (r:ℝ)⁻¹) (loss (E t))) :
    ∃ b : I → T.Point → ℝ, Family T b (fun i =>
      axisSet (baseAt y) (D i) (rise K j (E (E r))) (E (E r):ℝ)⁻¹ ∪
      torus y z (D i) (rise K j (E (E r))) (E (E r):ℝ)⁻¹) η ∧
      (∑ i, mass T.wt (clipEvent T (f i) (h i) (b i) τ (clipSize τ δ))) ≤ δ/16 :=
  (axisLayers (baseAt_zero y) (baseAt_add y) (D:=D)
    (fun _ _ m => torus_scaled (LinearChild.top (big.trans
      (((E.grows _).trans late).trans ((E.grows _).trans (E.grows _))))) m)).combine
    big late ht ht1 hd hd1 he hf hg

#print axioms product_formula
#print axioms join_base
end ConcreteF.Windows.Observe
