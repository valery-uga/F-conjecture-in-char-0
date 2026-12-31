import TagMatch

/-! Compare a later family directly to the transported horizontal tags.
The latter family is regenerated inside the original continuation. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono sites_fin)
open ConcreteF.TriEnergy.Signed (atCore)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Initial
set_option maxHeartbeats 700000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x u : ℕ} (o : Offer T x)

structure Reading (B : Finset (RatFunc Ground)) (h : RatFunc Ground)
    (R : ↥(labels o) → T.Active → Prop) (u : ℕ) where
  r : ℕ
  low : input u ≤ r
  room : jump 10 r ≤ jump 620000 (o.w 0)
  f : ↥(sites r) → T.Point → ℝ
  family : placed T h r (jump 13 r) r (LinearChild.loss (input u)) f
  cover : mass T.wt (agrees o B R u f) ≤ 3*allowance

theorem read_chart (core : Core T) (hx : Outer x) (live : Live o)
    (paid : u ≤ depth 999993) (start : priceSeed x ≤ u) (old : o.w 0 ≤ u)
    {m : Posn Ground} {h : RatFunc Ground} (hm : small omegaK actionDepth m)
    (chart : Charts m h) {B : Finset (RatFunc Ground)} (mem : B ⊆ opSet omegaK (P u))
    (linear : ∀ y ∈ B, isSection y) (dir : h ∈ opSet omegaK (P u))
    (line : isSection h) (nz : h ≠ 0) {R : ↥(labels o) → T.Active → Prop}
    (a : Reading o B h R u) :
    mass T.wt (fun i => Cert B (T.colors i) ∧ ∃ v, tag o v (T.back m i) ∧ ¬R v i) ≤
      6*allowance := by
  have le := old.trans (((jump 10).grows _).trans a.low)
  obtain ⟨g,good⟩ := renew o core hx live le a.room (by decide : 1 ≤ 2)
  have depth : E (E g.r) ≤ jump 13 a.r :=
    (Price.budget (Price.budget (((jump 2).grows g.r).trans g.cap))).trans (jump_order (by decide) _)
  have rp := primeP_prime.pos.trans_le (o.big.trans
    (((E.grows _).trans (o.earlier 0)).trans le))
  have right := a.family.lift g.low rp g.low depth
  apply match_chart o a.low core hx paid start hm chart mem linear dir line nz g good right
  refine (mass_mono T.wt_nn ?_).trans a.cover
  rintro i ⟨cert,no⟩
  refine ⟨cert,?_⟩
  rintro ⟨j,hj,ok⟩
  apply no
  exact ⟨siteMap g.low j,by rw [pad_in]; exact hj,ok⟩

#print axioms read_chart
end ConcreteF.Windows.Initial
