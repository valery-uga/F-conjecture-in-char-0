import StarDepth

/-! Join the single-place pole translation and the unstarred family at
their matched index. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Positive (Family singles)
open ConcreteF.TriEnergy.Signed (clipSize)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ExplicitCurve (E Size)
noncomputable section
namespace ConcreteF.Windows.Observe
open LinearChild (loss pos top)
open Regular (p100)
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {K : Size} {T : Table Ground} {s r j t : ℕ}
    {f h : ↥(sites s) → T.Point → ℝ} {δ τ η : ℝ}

theorem star_join (w : Bool) (big : primeP ≤ t) (late : E t ≤ r)
    (ht : loss t ≤ τ) (ht1 : τ ≤ 1) (hd : loss t ≤ δ) (hd1 : δ ≤ 1) (he : loss t ≤ η)
    (hf : Family T f (fun i => tests false false i.val (rise K (j+9) r) (loss r)) (loss (E t)))
    (hg : placed T (poleDir w) s (rise K (j+9) r) r (loss (E t)) h) :
    ∃ b : ↥(sites s) → T.Point → ℝ,
      Family T b (fun i => starTests w i.val (rise K j (E (E (E r)))) (loss (E (E (E r))))) (2*η) ∧
      (∑ i, mass T.wt (clipEvent T (f i) (h i) (b i) τ (clipSize τ δ))) ≤ δ/16 := by
  let D := rise K (j+4) (E (E r))
  let Y := fun i : ↥(sites s) => turns w i.val D (5*loss (E (E (E r))))
  have hi := big.trans ((E.grows _).trans late)
  obtain ⟨dep,mid,up⟩ := join_price (K:=K) (j:=j) hi
  have d : rise K j (E (E (E r))) + 20 ≤ D := by unfold D; omega
  have h1 := hi.trans (E.grows _)
  have h2 := h1.trans (E.grows _)
  have h3 := h2.trans (E.grows _)
  have cost : 5*loss (E (E (E r))) ≤ loss r := by
    have p := Regular.multiplied_inv hi ((by decide : 5 ≤ 100).trans (p100 hi))
      ((Budget.ground_le_E _).trans ((E.grows _).trans (E.grows _)))
    simpa using p
  have nn := (pos (big.trans (E.grows _))).le
  have restricted : Family T f Y (loss (E t)) := by
    refine Family.relax T hf nn le_rfl ?_
    intro i g a
    obtain ⟨sm,mv⟩ := test_mem.mp (Finset.mem_filter.mp a).1
    exact test_mem.mpr ⟨sm.mono up,weaken cost mv⟩
  let layers := axisLayers (I:=↥(sites s)) (Y:=Y) (D:=Subtype.val) (d:=D)
    (Alignment.shift0 (poleDir w)) (Row.motion_add _) (fun _ _ a => (Finset.mem_filter.mp a).2)
  have second : Family T h (fun i => layers.sets i (rise K (j+4+5) r) (loss r)) (loss (E t)) := by
    refine Family.relax T hg nn le_rfl ?_
    intro i g a
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp a
    exact (placeShifts_mem _ _).mpr ⟨u,(Signed.mem_addWin.mp hu).1,(Signed.mem_addWin.mp hu).2,rfl⟩
  obtain ⟨b,bf,miss⟩ := layers.combine (j:=j+4) big late ht ht1 hd hd1 he restricted second
  obtain ⟨a,ha,dr⟩ := bf.motion
  refine ⟨b,⟨bf.finite,bf.pos,bf.size,fun i => 2*a i,?_,?_⟩,miss⟩
  · simp only [mul_pow,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  intro i g h
  obtain ⟨l,hl,q,hq,rfl⟩ := star_factors w (top h3) d h
  have left : l ∈ layers.sets i D (loss (E (E r))) := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨m,z⟩ := Signed.mem_addWin.mp hu
    exact Finset.mem_image.mpr ⟨_,Signed.mem_addWin.mpr ⟨m,fun p hp =>
      (z p hp).trans (WordEst.inv_mono (p100 h2) (E.grows _))⟩,rfl⟩
  simp only [two_mul]
  exact (drift_mul (bf.finite i) _ _).trans (add_le_add
    (dr i l (Finset.mem_union_left _ left)) (dr i q (Finset.mem_union_right _ hq)))

#print axioms star_join
end ConcreteF.Windows.Observe
