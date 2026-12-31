import TagHomotheties

/-! Joining the two row dilations controls target scalars at the same place. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Signed (extMul extMul_mem)
open ConcreteF.TwoCenter (dilation)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {s r t j : ℕ} {τ δ η : ℝ}
  {f g : ↥(sites s) → T.Point → ℝ} {x y z : Pt Ground}

def scalarsAt (D : Groundˣ → Posn Ground) (s r n : ℕ) (v : ↥(sites s)) :=
  extMul D {v.val} (r:ℝ)⁻¹ n

theorem scalar_narrow {D : Groundˣ → Posn Ground} {w e n : ℕ} (hp : primeP ≤ r)
    (small : r ≤ w) (dep : e ≤ n) (v : ↥(sites s)) :
    scalarsAt D s w e v ⊆ scalarsAt D s r n v := by
  intro u hu
  obtain ⟨a,ha,wa,rfl⟩ := extMul_mem.mp hu
  exact extMul_mem.mpr ⟨a,opSet_mono _ dep ha,
    fun p h => (wa p h).trans (WordEst.inv_mono (p100 hp) small),rfl⟩

theorem join_rows (h : Good x y z) (j : ℕ) (big : primeP ≤ t) (late : E t ≤ r)
    (ht : loss t ≤ τ) (ht1 : τ ≤ 1) (hd : loss t ≤ δ) (hd1 : δ ≤ 1) (he : loss t ≤ η)
    (hf : Family T f (scalarsAt (parentRow y z) s r (jump (j+5) r)) (loss (E t)))
    (hg : Family T g (scalarsAt (childRow h) s r (jump (j+5) r)) (loss (E t))) :
    ∃ v : ↥(sites s) → T.Point → ℝ,
      Family T v (fun i => scalarsAt (dilation (sec y)) s (E (E r)) (jump j (E (E r))) i ∪
        scalarsAt (parentRow y z) s (E (E r)) (jump j (E (E r))) i) (2*η) ∧
      (∑ i, mass T.wt (clipEvent T (f i) (g i) (v i) τ (Signed.clipSize τ δ))) ≤ δ/16 := by
  have comm (i) (a) (ha : a ∈ scalarsAt (parentRow y z) s r (jump (j+5) r) i) (b) :
      Commute a (childRow h b) := by
    obtain ⟨v,_,_,rfl⟩ := extMul_mem.mp ha
    exact rows_commute h v b
  obtain ⟨v,out,miss⟩ := JointWindow.join_mul_at (child_unit h) (child_product h) j big
    late ht ht1 hd hd1 he hf hg comm
  have high := big.trans ((E.grows _).trans late)
  have low := (E.grows r).trans (E.grows _)
  have dep : jump j (E (E r)) ≤ jump (j+5) r :=
    ((jump j).mono (Price.budget (E_le_jump 0 r))).trans (jump_comp (by omega) (by omega))
  have kept := scalar_narrow (D:=parentRow y z) (s:=s) high low dep
  obtain ⟨e,cost,motion⟩ := out.motion
  refine ⟨v,⟨out.finite,out.pos,out.size,fun i => 2*|e i|,?_,?_⟩,miss⟩
  · simp only [mul_pow,sq_abs,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left cost (sq_nonneg _)
  intro i a ha
  change _ ≤ 2*|e i|
  rcases Finset.mem_union.mp ha with h1|h2
  · obtain ⟨q,mq,wq,rfl⟩ := extMul_mem.mp h1
    have d1 := motion i (childRow h q) (Finset.mem_union_left _
      (extMul_mem.mpr ⟨q,mq,wq,rfl⟩))
    have d2 := motion i (parentRow y z q) (Finset.mem_union_right _
      (kept i (extMul_mem.mpr ⟨q,mq,wq,rfl⟩)))
    have eq : dilation (sec y) q = childRow h q * (parentRow y z q)⁻¹ := by
      rw [ratio_row,mul_inv_cancel_right]
    rw [eq]
    refine (shift_product_drift T (out.finite i) _ _).trans ?_
    rw [rootNorm_inv_sub]
    linarith only [d1,d2,le_abs_self (e i)]
  exact (motion i _ (Finset.mem_union_right _ (kept i h2))).trans
    (by linarith only [le_abs_self (e i),abs_nonneg (e i)])

#print axioms join_rows
end ConcreteF.Windows.Regular
