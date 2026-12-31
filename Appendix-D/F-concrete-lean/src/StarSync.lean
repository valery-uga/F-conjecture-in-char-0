import StarLocal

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
open Regular (DoubleSupply)

theorem sync_bill (K : Size) (b : ℕ) :
    H 1264 (H 1264 (H 1262 (rise K 10))) (E (E b)) ≤ rise K 1269 b := by
  have f : H 1262 (rise K 10) ≤ rise K 1265 := fun x =>
    ((H 1262).mono (rise_order K (by decide : 10 ≤ 1264)) x).trans (rise_next K (by decide) _)
  have l : H 1264 (H 1262 (rise K 10)) ≤ rise K 1266 := fun x =>
    ((H 1264).mono f x).trans (rise_next K (by decide) _)
  exact ((H 1264).mono l _).trans ((rise_next K (by decide) _).trans
    (((rise K 1267).mono (Price.budget (E_le_jump 0 b))).trans (rise_after K (by decide) (by decide))))

theorem synchronize (core : Envelope T) (big : primeP ≤ p) (le : p+2 ≤ u)
    (early : jump 1011 u ≤ b) (K : Size) (room : rise K 1269 b ≤ actionDepth) :
    ∃ r, E (E b) ≤ r ∧ rise K 10 r ≤ rise K 1269 b ∧
      Full T (childAt T p) r (rise K 10 r) (loss (P (horCost u))) (loss u) (loss (E b)) ∧
      ∀ w, DoubleSupply T (childAt T p) (poleDir w) r (rise K 10 r)
        (planeOut (poleSeed u)) (20*loss u) (loss (E b)) := by
  have pu := (Nat.le_add_right _ _).trans le
  have ub := ((jump 1011).grows _).trans early
  have high := big.trans (pu.trans ub)
  have eb := (E.grows b).trans (E.grows _)
  have he := high.trans (E.grows _)
  have hi := high.trans eb
  have fee : 4*loss (E (E b)) ≤ loss (E b) := by
    simpa using Regular.multiplied_inv he ((by decide : 4 ≤ 100).trans (p100 he)) (Budget.ground_le_E _)
  have pp (w) := pole_local w core big le (early.trans eb)
    (WordEst.inv_mono (p100 he) (E.grows _))
  have bill := sync_bill K b
  have left := (ExplicitCurve.H 1264 (H 1264 (H 1262 (rise K 10)))).grows (E (E b))
  have late := ((jump 1010).mono (Regular.step_price u)).trans
    ((jump_comp (by decide : 1010 < 1011) (by decide : 106 < 1011)).trans (early.trans eb))
  have full := horizontal_group core big pu late (left.trans (bill.trans room)) fee
  obtain ⟨s,bs,ls,f⟩ := pp false (H 1264 (H 1262 (rise K 10))) _ le_rfl (bill.trans room)
  obtain ⟨t,st,lt,g⟩ := pp true (H 1262 (rise K 10)) s bs (ls.trans (bill.trans room))
  obtain ⟨r,tr,lr,h⟩ := full (rise K 10) t (bs.trans st) (lt.trans (ls.trans (bill.trans room)))
  refine ⟨r,bs.trans (st.trans tr),lr.trans (lt.trans (ls.trans bill)),h,?_⟩
  intro w
  cases w
  · exact f.later (hi.trans bs) (st.trans tr) (lr.trans lt)
  exact g.later (hi.trans (bs.trans st)) tr lr

#print axioms synchronize
end ConcreteF.Windows.Observe
