import TagExtend

/-! Separate the input to the error estimates from the later size of the place lists. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open RationalSections.LabelHeight RationalSections.Localization
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono sites_fin)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 230000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {s t u w : ℕ} {τ : ℝ}

def siteMap (le : s ≤ t) : ↥(sites s) ↪ ↥(sites t) :=
  ⟨fun v => ⟨v.val, sites_mono le v.property⟩,fun _ _ e => Subtype.ext (congrArg (fun j : ↥(sites t) => j.val) e)⟩

def placed (T : Table Ground) (h : RatFunc Ground) (s d b : ℕ)
    (η : ℝ) (f : ↥(sites s) → T.Point → ℝ) :=
  Family T f (singles (Row.motion h) (sites s) d b) η

theorem placed.lift {h : RatFunc Ground} {b d B D : ℕ} {η : ℝ}
    {f : ↥(sites s) → T.Point → ℝ}
    (a : placed T h s d b η f) (le : s ≤ t) (hb : 0 < b) (small : b ≤ B) (fit : D ≤ d) :
    placed T h t D B η (Positive.pad (siteMap le) f) :=
  Family.pad_to a (siteMap le) (fun v => Signed.add_mono _ {v.val} fit hb small)

theorem onSites {B : Finset (RatFunc Ground)} {h : RatFunc Ground}
    {f g : ↥(sites t) → T.Point → ℝ} (pos : 0 < τ) (top : τ ≤ 1) (hpw : 0 < w) (hw : w ≤ t)
    (coarse : ∀ v : PrimeOf Ground, Sum.inr v ∈ sites t → Ideal.absNorm v.asIdeal ≤ P t)
     {j : ℕ} {η : ℝ} (L : primeP ≤ j) (U : j ≤ t) (hp : 0 < η)
    (size : Tree.levels (separationError τ (tol/4) η / 2) ≤ t)
    (exclusion : TranslationExclusion T (fun i => Cert B (T.colors i))
      ((Row.scalars omegaK j).image (Row.motion h))
      ((tol/4/4)*(separationLevel τ (tol/4))^2) η)
    (L1 : Family T f (singles (Row.motion h) (sites t) (E (E t)) w)
      (separationError τ (tol/4) η))
    (L2 : Family T g (singles (Row.motion h) (sites t) (E (E t)) w)
      (separationError τ (tol/4) η)) :
    mass T.wt (conflict T (fun i => Cert B (T.colors i)) f g τ) ≤ tol :=
  consistent_ground (Row.motion h) (sites t) (Alignment.shift0 h) (Row.motion_add h)
    L U hpw hw coarse
    (Z := Row.scalars omegaK j) (fun _ hz => Row.scalar_iff.mp hz)
    pos top allowance_pos tol_le hp size T (fun i => Cert B (T.colors i))
    exclusion L1 L2

theorem compare_sites (core : Core T) (big : primeP ≤ u) (paid : u ≤ depth 999993)
    (rate : (u:ℝ)⁻¹ ≤ τ) (top : τ ≤ 1) (early : Price.limit u ≤ t)
    (pos : 0 < w) (wid : w ≤ t)
    {B : Finset (RatFunc Ground)} {h : RatFunc Ground}
    (labels : B ⊆ opSet omegaK (P u)) (linear : ∀ y ∈ B, isSection y)
    (dir : h ∈ opSet omegaK (P u)) (line : isSection h) (nz : h ≠ 0)
    {f g : ↥(sites t) → T.Point → ℝ}
    (a : placed T h t (E (E t)) w (((Price.need u:ℝ)^8)⁻¹) f)
    (b : placed T h t (E (E t)) w (((Price.need u:ℝ)^8)⁻¹) g) :
    mass T.wt (conflict T (fun i => Cert B (T.colors i)) f g τ) ≤ allowance := by
  have hu := big.trans (P.grows _)
  have lo := Regular.p100 hu
  have high := (Nat.le_add_right _ _).trans (Row.wide_bound lo)
  have tp := (WordEst.inv_pos_of (Regular.p100 big)).trans_le rate
  have r := Price.rates big rate
  have cost := (P.grows (Row.cap (Row.wide (P u)))).trans (Row.need_wide lo)
  have sz := cost.trans ((P.grows _).trans early)
  have st := hu.trans (high.trans ((Row.seed_lower _).trans (Row.seed_le_cap _)))
  have ex : TranslationExclusion T (fun i => Cert B (T.colors i))
      ((Row.scalars omegaK (Row.cap (Row.wide (P u)))).image (Row.motion h))
      (budgetMass τ) (Row.precisionAt (P u)) :=
    Row.regular_linear T (budgetMass_ok tp top) lo (Price.enough big rate) nz line dir
      labels linear core.tests core.expand (Price.action paid) _ (fun _ q => q)
  have drift : 0 < Row.precisionAt (P u) := Row.rate_pos (lo.trans high)
  have coarse : ∀ v : PrimeOf Ground, Sum.inr v ∈ sites t → Ideal.absNorm v.asIdeal ≤ P t :=
    fun v hv => ((sites_fin t v).mp hv).trans (P.grows _)
  unfold placed at a b
  have kn := r.1
  unfold Price.drift at kn
  have l := raise_bound (f := f) a (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)) kn
  have k := raise_bound (f := g) b (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)) kn
  have n : Tree.levels (separationError τ (tol/4) (Row.precisionAt (P u)) / 2) ≤ t :=
    r.2.trans early
  unfold budgetMass at ex
  exact onSites tp top pos wid coarse st sz drift n ex l k

#print axioms compare_sites
end ConcreteF.Windows
