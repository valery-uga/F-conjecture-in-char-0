import TagBaseExtend

/-! Synchronize base extensions by using the second calculation as the
continuation of the first. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (atCore moveConst targets workPrecision workError)
open ConcreteF.JointWindow (UnitVector Across)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x r s w : ℕ} {τ δ η : ℝ}
    {f : Fin 2 → ↥(sites s) → T.Point → ℝ} {g : T.Point → ℝ}

def bothCost (K : Size) := H 0 (H 0 K)

def missed (T : Table Ground) (p : ℕ) (f : ↥(sites s) → T.Point → ℝ)
    (g : T.Point → ℝ) (y : ↥(sites s) → T.Point → ℝ) (τ δ : ℝ) (l : T.Active) :=
  Cert (plane p) (T.colors l) ∧ (∃ v, τ ≤ atCore T (f v) l) ∧ τ ≤ atCore T g l ∧
        ¬∃ v, Signed.level τ δ ≤ atCore T (y v) l

theorem row_narrow {b d e : ℕ} (pos : 0 < w) (le : w ≤ b) (dep : d ≤ e)
    (i : Fin 2) (v : ↥(sites s)) : rowTests s b d i v ⊆ rowTests s w e i v :=
  Finset.union_subset_union (Finset.union_subset_union
    (Signed.add_mono _ _ dep pos le) (Signed.add_mono _ _ dep pos le)) (Signed.extMul_mono dep)

theorem two_axes (K : Size) (core : Core T)
    (big : primeP ≤ x) (early : p+2 ≤ x) (price : frameSize x ≤ r) (fit : bothCost K r ≤ actionDepth)
    (high : primeP ≤ s) (low : E s ≤ w) (endAt : w ≤ r)
    (ht : LinearChild.loss x ≤ τ) (ht1 : τ ≤ 1) (hd : LinearChild.loss x ≤ δ)
    (hd1 : δ ≤ 1) (hη : LinearChild.loss r ≤ η)
    (inp : ∀ i, Positive.Family T (f i) (targets moveConst (Tree.pairAction Ground i) (sites s)
      (cutWindow s) (bothCost K r) w) (workPrecision τ δ (starRate x) η))
    (hg : UnitVector T g)
    (dg : Across T g baseShift (sites r) (r:ℝ)⁻¹ (bothCost K r) (2*workError τ δ (starRate x) η)) :
    ∃ b, r ≤ b ∧ K b ≤ bothCost K r ∧ ∀ i, ∃ y : ↥(sites s) → T.Point → ℝ,
      Positive.Family T y (rowTests s b (K b) i) (2*η) ∧ mass T.wt (missed T p (f i) g y τ δ) < δ := by
  have hr := big.trans ((frame_le x).trans price)
  have l := Regular.p100 hr
  have pos := primeP_prime.pos.trans_le hr
  have ηp := (LinearChild.pos hr).trans_le hη
  obtain ⟨a,ra,ca,y0,f0,m0⟩ := extend_base (H 0 K) core big early price
    (((bothCost K).grows _).trans fit) high low endAt ht ht1 hd hd1 hη 0 (inp 0) hg dg
  have low' := (WordEst.inv_mono l ra).trans hη
  have dg' := dg.weaken (sites_mono ra) (WordEst.inv_mono l ra) ca le_rfl
  have ep := (LinearChild.pos big).trans_le ht
  have dp := (LinearChild.pos big).trans_le hd
  have up := separationError_pos (Signed.level_bounds ep ht1 dp hd1).1
    (by positivity : 0 < δ/10^6) ((LinearChild.pos (frame_big big)).trans_le (star_precision big))
  have nn : 0 ≤ workPrecision τ δ (starRate x) η :=
    (Signed.cut_rates ep ht1 dp hd1 up ηp).2.2.2.1.le
  have wp := primeP_prime.pos.trans_le (high.trans ((E.grows _).trans low))
  obtain ⟨b,ab,cb,y1,f1,m1⟩ := extend_base K core big early (price.trans ra)
    (((H 0 K).grows _).trans (ca.trans fit)) high low (endAt.trans ra) ht ht1 hd hd1 low' 1
    (Positive.Family.relax T (inp 1) nn le_rfl (fun _ => Finset.union_subset_union
      (Signed.add_mono _ _ ca wp le_rfl) (Signed.extMul_mono ca))) hg dg'
  refine ⟨b,ra.trans ab,cb.trans ca,?_⟩
  intro i
  fin_cases i
  · exact ⟨y0,Positive.Family.relax T f0 (by positivity) le_rfl
      (row_narrow (pos.trans_le ra) ab cb 0),m0⟩
  exact ⟨y1,f1,m1⟩

#print axioms two_axes
end ConcreteF.Windows.Regular
