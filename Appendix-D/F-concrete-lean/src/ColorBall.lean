import ColorCharge
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Colors
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular
open Residual.FixedField (sites_fin)
variable {T : Table Ground} {p q r j i k n t s l b D : ℕ} {V : Type} [Fintype V]
    {π : V → PrimeOf Ground} {A : V → T.Active → Prop}

theorem ball (core : Core T) (a : ColorInput T p r k π A)
    (early : ActiveControl T p r i j π A) (fine : Tags T q s)
    (late : ActiveControl T q fine.r l b π (fun v => fine.part (π v)))
    (large : P (E early.atTime) ≤ q) (qn : q ≤ n) (old : n+2 ≤ jump j early.atTime)
    (new : n+2 ≤ jump b late.atTime) (room : n+3 ≤ actionDepth)
    (lt : fine.r ≤ t) (cap : t ≤ actionDepth) (fit : E (E t) ≤ jump (s+5) fine.r)
    (paid : E (E t) ≤ jump k r)
    (g : Affine T p p t D (initialRate q)) (dd : E (E t) ≤ D) :
    ∃ e : V → ℝ, ∑ v, e v ≤ 1/2^900 ∧
      ∀ v, CongruenceLaw (π v) (late.d v) omegaK n (Final.cut T.wt (A v)) T.colors (e v) := by
  have pr := ((jump 1000).grows _).trans a.low
  have rq := early.low.trans (((E.grows _).trans (P.grows _)).trans large)
  have pq := pr.trans rq
  have qr := ((jump 1000).grows _).trans fine.low
  have big := a.big.trans pq
  let e := fun v => mass T.wt (rejected T (A v) p g.f (π v)) +
    (early.error v + (fee A q v + fee A q v)) + late.error v
  refine ⟨fun v => e v + e v,?_,fun v => undirected ?_⟩
  · have cs := fee_sum a (((P.mono (E.mono early.low))).trans large)
    have bound := rejected_sum a core (rq.trans (qr.trans lt)) paid g dd
      (inv_nonneg.mpr (Nat.cast_nonneg _))
      (WordEst.inv_mono (p100 (a.big.trans ((jump 1000).grows _))) ((jump 1000).mono pq))
    have le : ∑ v, late.error v ≤ loss p := late.sum.trans (WordEst.inv_mono (p100 a.big) pq)
    have low : loss p ≤ 1/2^1200 := by
      rw [loss,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast primeP_large_1200.trans a.big)
    simp only [e,Finset.sum_add_distrib]
    have total := add_le_add (add_le_add bound (add_le_add early.sum (add_le_add cs cs))) le
    refine (add_le_add total total).trans ?_
    refine le_trans (b := 14 * loss p) (by linarith only) ?_
    exact (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 14)).trans (by
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast (by decide +kernel : (14:ℕ)*2^900 ≤ 2^1200))
  intro x y hx hy bx _ c
  by_cases live : ∃ u, A v u
  · obtain ⟨u,hu⟩ := live
    obtain ⟨w,eq,_⟩ := a.high v u hu
    have norm := ((sites_fin r (π v)).mp (by rw [←eq]; exact w.property)).trans early.low
    obtain ⟨z,hz,near⟩ := net (a.big.trans (pr.trans early.low)) (early.bound v).2 norm bx
    have inc := (P.mono (E.grows early.atTime)).trans large
    simp only [e,fee,if_pos (show ∃ u, A v u from ⟨u,hu⟩)]
    exact combine core a early fine late pq qn old new room lt cap fit
      (Positive.Family.relax T g.const (inv_nonneg.mpr (Nat.cast_nonneg _)) le_rfl
        (fun _ => Signed.add_mono _ _ dd (primeP_prime.pos.trans_le (big.trans (qr.trans lt))) le_rfl))
      v (points_mono inc hz) hx hy near c
  have no : ∀ u, ¬ A v u := not_exists.mp live
  have ev : 0 ≤ e v := by
    simp only [e,fee,if_neg live]
    exact add_nonneg (add_nonneg (mass_nn T.wt_nn _) (add_nonneg (error_nn early pr v)
      (add_nonneg le_rfl le_rfl))) (error_nn late qr v)
  refine le_trans ?_ ev
  simp [mass,no,Final.flag]

#print axioms ball
end ConcreteF.Windows.Colors
