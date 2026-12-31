import TagTransport

/-! A single right-hand family suffices for either chart comparison. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono sites_fin)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Initial
set_option maxHeartbeats 700000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x u : ℕ} (o : Offer T x)

def input (u : ℕ) := jump 10 u

theorem input_fee (hu : primeP ≤ u) : LinearChild.loss (input u) ≤ ((Price.need u:ℝ)^8)⁻¹ := by
  have cost := (Row.Sc.pow_le_P (Regular.p100 (hu.trans (Price.need_ge _)))
    (by decide : 8 ≤ 125))
  have lim : Price.limit u ≤ input u :=
    ((E.grows _).trans (E.grows _)).trans ((Price.tests_le _).trans (jump_order (by decide) _))
  have p : (0:ℝ) < Price.need u := Nat.cast_pos.mpr
    (primeP_prime.pos.trans_le (hu.trans (Price.need_ge _)))
  apply inv_anti₀ (pow_pos p _)
  exact_mod_cast cost.trans lim

def agrees {r : ℕ} (B : Finset (RatFunc Ground)) (R : ↥(labels o) → T.Active → Prop)
    (u : ℕ) (g : ↥(sites r) → T.Point → ℝ) (i : T.Active) :=
  Cert B (T.colors i) ∧ ¬∃ j, LinearChild.loss u ≤ atCore T (g j) i ∧
    ∀ v, j.val = Sum.inr v.val → R v i

theorem match_chart {t : ℕ} (later : input u ≤ t) (core : Core T) (hx : Outer x)
    (paid : u ≤ depth 999993) (start : priceSeed x ≤ u)
    {m : Posn Ground} {h : RatFunc Ground} (hm : small omegaK actionDepth m)
    (chart : Charts m h) {B : Finset (RatFunc Ground)} (labels : B ⊆ opSet omegaK (P u))
    (linear : ∀ y ∈ B, isSection y) (dir : h ∈ opSet omegaK (P u))
    (line : isSection h) (nz : h ≠ 0)
    (g : Fresh T x t 2)
    (ok : mass T.wt (fun i => ¬matched o g.f i) ≤ 2*allowance)
    {R : ↥(Initial.labels o) → T.Active → Prop}
    {f : ↥(sites g.r) → T.Point → ℝ}
    (right : placed T h g.r (E (E g.r)) g.r (LinearChild.loss (input u)) f)
    (cover : mass T.wt (agrees o B R u f) ≤ 3*allowance) :
    mass T.wt (fun i => Cert B (T.colors i) ∧ ∃ v, tag o v (T.back m i) ∧ ¬R v i) ≤
      6*allowance := by
  have big := hx.large.trans (((jump 3).grows _).trans start)
  have up : Price.limit u ≤ g.r := ((E.grows _).trans (E.grows _)).trans
    ((Price.tests_le _).trans ((jump_order (by decide : 6 ≤ 10) _).trans (later.trans g.low)))
  have pos := primeP_prime.pos.trans_le (big.trans (((jump 10).grows _).trans (later.trans g.low)))
  have dep : E (E g.r) ≤ jump 2 g.r :=
    (Price.budget (E_le_jump 0 g.r)).trans (jump_order (by decide) _)
  have left := g.family.push chart
  have lt : placed T h g.r (E (E g.r)) g.r (LinearChild.loss t)
      (fun v => shift T m (g.f v)) := by
    obtain ⟨r,hr,dr⟩ := left.motion
    exact ⟨left.finite,left.pos,left.size,r,hr,
      fun i v hv => dr i v (Signed.add_mono _ _ dep pos le_rfl hv)⟩
  have fee := input_fee big
  have nn : 0 ≤ LinearChild.loss (input u) := inv_nonneg.mpr (Nat.cast_nonneg _)
  have c := compare_sites core big paid le_rfl (LinearChild.top big) up pos le_rfl labels
    linear dir line nz (raise_bound lt (inv_nonneg.mpr (Nat.cast_nonneg _)) ((WordEst.inv_mono (Regular.p100 (big.trans ((jump 10).grows _))) later).trans fee)) (raise_bound right nn fee)
  have miss := (T.back_mass m (fun i => ¬matched o g.f i)).le.trans ok
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn miss
    (mass_or T.wt_nn cover c)).trans_eq (by ring))
  rintro i ⟨cert,v,tagged,no⟩
  by_cases mg : matched o g.f (T.back m i)
  · obtain ⟨j,eq,high⟩ := mg v tagged
    right
    by_cases bad : agrees o B R u f i
    · exact .inl bad
    obtain ⟨k,hk,same⟩ := not_not.mp (fun fail => bad ⟨cert,fail⟩)
    refine .inr ⟨cert,j,k,fun e => no (same v (e ▸ eq)),?_,hk⟩
    change _ ≤ atCore T (TriEnergy.shift T m (g.f j)) i
    rw [back_value hm _ _ tagged.2.1]
    exact (WordEst.inv_mono (Regular.p100 (hx.large.trans ((jump 3).grows _))) start).trans
      ((joint_level hx).2.2.trans high)
  exact .inl mg

#print axioms match_chart
end ConcreteF.Windows.Initial
