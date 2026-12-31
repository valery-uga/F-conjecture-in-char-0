import ReturnMotion

/-! The second localized direction keeps the same constant-motion tests. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (atCore workPrecision workError)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.TwoCenter (dilation)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1150000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x r s w : ℕ} {τ δ η ρ : ℝ}
  {f : ↥(sites s) → T.Point → ℝ} {g : T.Point → ℝ} {h z : RatFunc Ground}
variable {u b : ℕ} {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {A : T.Active → Prop} {α β : ℝ}

structure PairSupply (T : Table Ground) (A : T.Active → Prop)
    (act : Ground → Posn Ground) (D : Groundˣ → Posn Ground)
    (z : RatFunc Ground) (s w d : ℕ) (τ α η : ℝ) where
  f : ↥(sites s) → T.Point → ℝ
  family : Positive.Family T f (Signed.targets act D (sites s) (loss w) d w) η
  keep : placed T z s d w η f
  cover : mass T.wt (emptyAt T A f τ) ≤ α

theorem carry_axis (K : Size) (core : Core T)
    (ax : Signed.Scales act D) (comm : ∀ a c, Commute (Row.motion z a) (act c))
    (nz : z ≠ 0) (lin : isSection z) (dir : z ∈ opSet omegaK (stage (planeSeed u)))
    (big : primeP ≤ p) (early : p+2 ≤ u) (ub : u ≤ b) (later : planeCost b ≤ r)
    (fit : r ≤ actionDepth) (high : primeP ≤ s) (low : E s ≤ w) (endAt : w ≤ r)
    (sub : ∀ i, A i → Cert (plane p) (T.colors i))
    (nn : 0 ≤ ρ) (pr : ρ ≤ 2*loss (planeCost b))
    (inp : Positive.Family T f (Signed.targets (Row.motion z) D (sites s)
      (loss w) (H 0 K r) w) ρ)
    (cf : mass T.wt (emptyAt T A f (planeLevel u)) ≤ α)
    (hg : UnitVector T g)
    (dg : Across T g act (sites r) (loss r) (H 0 K r) (2*loss (planeCost b)))
    (cg : mass T.wt (fun i => A i ∧ atCore T g i < planeLevel u) ≤ β) :
    ∃ l, r ≤ l ∧ K l ≤ H 0 K r ∧
      Nonempty (PairSupply T A act D z s l (K l) (planeOut u) (α+β+loss u) (loss b)) := by
  have hi := big.trans ((Nat.le_add_right _ 2).trans early)
  have hp := hi.trans ub
  have up : u ≤ stage (planeSeed u) := ((jump 130).grows _).trans ((jump 3).grows _)
  obtain ⟨fr,pay,rate⟩ := plane_payment hi ub (le_refl (loss b))
  obtain ⟨_,_,one,lev⟩ := plane_values hi
  have rb := ((jump 155).grows b).trans later
  obtain ⟨l,rl,kl,y,fy,keep,exc⟩ := extend_axis K core ax comm nz lin dir
    (hi.trans up) (early.trans up) (fr.trans later) fit high low endAt
    le_rfl one (WordEst.inv_mono (p100 hi) up) (top hi)
    (WordEst.inv_mono (p100 hp) rb) nn (pr.trans pay) inp hg
    (dg.weaken (Finset.Subset.refl _) le_rfl le_rfl (mul_le_mul_of_nonneg_left rate (by norm_num)))
  refine ⟨l,rl,kl,⟨⟨y,fy,keep,?_⟩⟩⟩
  refine (mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn (mass_or T.wt_nn cf cg) exc.le)
  rintro i ⟨on,no⟩
  by_cases yes : ∃ v, planeLevel u ≤ atCore T (f v) i
  · rcases lt_or_ge (atCore T g i) (planeLevel u) with lo|ok
    · exact Or.inl (Or.inr ⟨on,lo⟩)
    exact Or.inr ⟨sub i on,yes,ok,fun ⟨v,h⟩ => no ⟨v,lev.trans h⟩⟩
  exact Or.inl (Or.inl ⟨on,yes⟩)

#print axioms carry_axis
end ConcreteF.Windows.Regular
