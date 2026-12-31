import StarPole

/-! The constant and homothety tests required for adjoining a pole. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.TwoCenter (dilation)
open ExplicitCurve (E P H Size)
open RationalSections.Localization (placeNorm AllPlaces)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular (p100 advance planeLevel planeOut planeSeed planeCost)
variable {T : Table Ground} {p u s d n r : ℕ} {η : ℝ}
    {f : ↥(sites s) → T.Point → ℝ}

variable {b : ℕ}
open ConcreteF.JointWindow (UnitVector Across)
open Regular (DoubleDelayed emptyAt)

theorem pole_local (w : Bool) (core : Envelope T) (big : primeP ≤ p) (le : p+2 ≤ u)
    (early : jump 1011 u ≤ b) (fee : loss b ≤ η) :
    DoubleDelayed T (childAt T p) (poleDir w) 1264 b (planeOut (poleSeed u)) (20*loss u) η := by
  intro K d bd room
  have pu := (Nat.le_add_right _ _).trans le
  have hi := big.trans pu
  have ub := ((jump 1011).grows _).trans early
  have ud := ub.trans bd
  have hp := hi.trans ud
  let k := planeCost d
  have dk : d ≤ k := (jump 155).grows d
  have high := hp.trans dk
  have ke := E.grows k
  have bill := pole_start K d
  have paid := ((H 1262 (rise K 30)).grows _).trans (bill.trans room)
  have delay := (jump_comp (by decide : 1010 < 1011) (by decide : 106 < 1011)).trans
    (early.trans (bd.trans (dk.trans ke)))
  have size : 4*loss (E k) ≤ loss k := by
    simpa using Regular.multiplied_inv high ((by decide : 4 ≤ 100).trans (p100 high))
      (Budget.ground_le_E _)
  have f := horizontal_group core big pu
    (((jump 1010).mono (Regular.step_price u)).trans delay) paid size
  obtain ⟨s,ks,lim,z,fz,cz⟩ := f (rise K 30) (E k) le_rfl (bill.trans room)
  have kb := ke.trans ks
  have hs := high.trans kb
  have ks' := kb.trans (E.grows s)
  have ps : poleSeed u ≤ d := (jump_order (by decide : 580 ≤ 1011) _).trans (early.trans bd)
  have ex := (pole_price hi).2.2.trans (ps.trans (dk.trans ks'))
  have cap := (pole_bill K s).trans (lim.trans bill)
  have ready := ((jump_order (by decide : 561 ≤ 1011) u).trans
    (early.trans (bd.trans (dk.trans (ke.trans paid)))))
  obtain ⟨r,sr,price,g,hg,dg,cg⟩ := full_pole w core.charts big le (H 0 K) ex
    (cap.trans room) ready (WordEst.inv_mono (p100 high) ks') (top high)
  have er := ks'.trans sr
  have paidR := ((H 0 K).grows _).trans (price.trans (cap.trans room))
  have target := (targets hs fz (pos high).le)
  have good := hi.trans ((jump 580).grows _)
  let q := Regular.stage (planeSeed (poleSeed u))
  have sq : poleSeed u ≤ q := ((jump 130).grows _).trans ((jump 3).grows _)
  have eq : loss d ≤ η := (WordEst.inv_mono (p100 (hi.trans ub)) bd).trans fee
  obtain ⟨fr,prec,rate⟩ := Regular.plane_payment good ps eq
  obtain ⟨_,_,one,lvl⟩ := Regular.plane_values good
  have qq : loss q ≤ loss (poleSeed u) := WordEst.inv_mono (p100 good) sq
  have eta := (WordEst.inv_mono (p100 hp) (dk.trans er)).trans eq
  have nn := (pos high).le
  have drift := (le_mul_of_one_le_left nn (by norm_num : (1:ℝ) ≤ 2)).trans prec
  have sup := price.trans (pole_bill K s)
  obtain ⟨v,rv,kv,out,fh,fc,bad⟩ := Regular.scalar_second K core.charts.core
    (good.trans sq) (le.trans (((jump 580).grows u).trans sq)) (fr.trans er) paidR
    hs le_rfl sr le_rfl one qq (top good) eta nn drift
    (Family.relax T target nn le_rfl (fun _ => Finset.union_subset_union
      (Signed.add_mono _ _ sup (primeP_prime.pos.trans_le (hs.trans (E.grows _))) le_rfl)
      (Signed.extMul_mono sup))) hg
    (dg.weaken (Finset.Subset.refl _) le_rfl le_rfl (mul_le_mul_of_nonneg_left rate (by norm_num)))
  have sv := (E.grows _).trans (sr.trans rv)
  have vp := primeP_prime.pos.trans_le (hs.trans sv)
  refine ⟨v,dk.trans (er.trans rv),kv.trans (price.trans cap),_,fh.lift sv vp le_rfl le_rfl,
    fc.lift sv vp le_rfl le_rfl,Regular.pad_cover _ (fun _ i => i) lvl ?_⟩
  have cheap : loss (poleSeed u) ≤ loss u := WordEst.inv_mono (p100 hi) ((jump 580).grows u)
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn cz (mass_or T.wt_nn cg bad.le)).trans
    (by linarith only [cheap]))
  rintro i ⟨on,no⟩
  by_cases hit : ∃ l, loss (P (horCost u)) ≤ Signed.atCore T (z l) i
  · obtain ⟨l,hl⟩ := hit
    rcases lt_or_ge (g (row T T.core i)) (PoleWork.threshold u) with lo|yes
    · exact Or.inr (Or.inl ⟨on,lo⟩)
    exact Or.inr (Or.inr ⟨on.2,⟨l,(pole_price hi).1.trans hl⟩,(pole_price hi).2.1.trans yes,no⟩)
  exact Or.inl ⟨on,hit⟩

#print axioms pole_local
end ConcreteF.Windows.Observe
