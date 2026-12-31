import StarMatch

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

structure Trio (T : Table Ground) (p r d n : ℕ) (τ δ η : ℝ) where
  main : ↥(sites r) → T.Point → ℝ
  side : Bool → ↥(sites r) → T.Point → ℝ
  family : Family T main (fun i => tests false false i.val n (loss d)) η
  starred : ∀ w, Family T (side w) (fun i => starTests w i.val n (loss d)) η
  miss : mass T.wt (fun u => childAt T p u ∧ ¬∃ i,
    τ ≤ Signed.atCore T (main i) u ∧ ∀ w, τ ≤ Signed.atCore T (side w i) u) ≤ δ

def commonLevel (u : ℕ) := loss (E (starIndex u))

theorem trio (core : Envelope T) (big : primeP ≤ p) (le : p+2 ≤ u)
    (early : jump 1011 u ≤ b) (K : Size) (room : rise K 1269 b ≤ actionDepth) :
    ∃ r, E (E b) ≤ r ∧ rise K 10 r ≤ rise K 1269 b ∧
      Nonempty (Trio T p r (E (E (E r))) (rise K 1 (E (E (E r))))
        (commonLevel u) (45*loss u) (2*loss b)) := by
  obtain ⟨r,low,cap,⟨f,fam,cov⟩,pole⟩ := synchronize core big le early K room
  have pu := (Nat.le_add_right _ _).trans le
  have hi := big.trans pu
  have ub := ((jump 1011).grows _).trans early
  have hb := hi.trans ub
  have high : primeP ≤ starIndex u := hi.trans ((jump 585).grows _)
  have sb : starIndex u ≤ b := (jump_order (by decide : 585 ≤ 1011) u).trans early
  have er := (E.grows _).trans low
  have br := (E.grows _).trans er
  have hr := hb.trans br
  have paid := ((rise K 10).grows _).trans (cap.trans room)
  have th : loss b ≤ loss (starIndex u) := WordEst.inv_mono (p100 high) sb
  have small : loss (starIndex u) ≤ loss u := WordEst.inv_mono (p100 hi) ((jump 585).grows _)
  have step := beta_price high le_rfl small
  have none : Tracks T (chosen T p u f) f (loss (starIndex u)) 0 := by
    have no (i) : ¬ ∃ v, chosen T p u f v i ∧ Signed.atCore T (f v) i < loss (starIndex u) :=
      fun ⟨_,h,l⟩ => l.not_ge h.2
    simp only [Tracks,mass,flag_false (no _),mul_zero,Finset.sum_const_zero,le_refl]
  have each (w) : ∃ g : ↥(sites r) → T.Point → ℝ,
      Family T g (fun i => starTests w i.val (rise K 1 (E (E (E r)))) (loss (E (E (E r))))) (2*loss b) ∧
      Tracks T (chosen T p u f) g (commonLevel u) (22*loss u) := by
    obtain ⟨z,mz,mc,cz⟩ := pole w
    have a := selected_pole core.charts.core big pu early low paid fam mc cz
    obtain ⟨g,fg,miss⟩ := star_join (K:=K) (j:=1) w hb er th (top high) (th.trans small)
      (top hi) le_rfl fam mz
    exact ⟨g,fg,(none.join a miss).weaken (fun _ _ h => h) step (by linarith only [pos hi])⟩
  choose g fg cg using each
  have dep : rise K 1 (E (E (E r))) ≤ rise K 10 r :=
    ((rise K 1).mono (Price.budget (Price.budget (E_le_jump 0 _)))).trans
      (rise_after K (by decide) (by decide))
  have up : r ≤ E (E (E r)) := (E.grows _).trans ((E.grows _).trans (E.grows _))
  have cost : loss (E b) ≤ 2*loss b :=
    (WordEst.inv_mono (p100 hb) (E.grows _)).trans (le_mul_of_one_le_left (pos hb).le (by norm_num))
  refine ⟨r,low,cap,⟨⟨f,g,Family.relax T fam (pos (hb.trans (E.grows _))).le cost
    (fun _ => test_mono hr up dep),fg,?_⟩⟩⟩
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn cov (mass_or T.wt_nn (cg false) (cg true))).trans_eq
    (by ring))
  rintro i ⟨on,no⟩
  by_cases hit : ∃ j, loss (P (horCost u)) ≤ Signed.atCore T (f j) i
  · obtain ⟨j,hj⟩ := hit
    have seen := (star_level hi).1.trans hj
    have ch : chosen T p u f j i := ⟨on,seen⟩
    have l : commonLevel u ≤ Signed.atCore T (f j) i :=
      (WordEst.inv_mono (p100 high) (E.grows _)).trans seen
    right
    by_cases ok : commonLevel u ≤ Signed.atCore T (g false j) i
    · exact Or.inr ⟨j,ch,lt_of_not_ge fun h => no ⟨j,l,fun w => by cases w; exact ok; exact h⟩⟩
    exact Or.inl ⟨j,ch,lt_of_not_ge ok⟩
  exact Or.inl ⟨on,hit⟩

#print axioms trio
end ConcreteF.Windows.Observe
