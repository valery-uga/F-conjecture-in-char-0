import ResidualLocal

/-!
# The combined horizontal conclusion in the bounded chart

The table selects a frame before the regular subevent, linear list,
and additive witness are given. On the intersection of that subevent
with the tricolor event and the support at threshold τ of the additive
witness, the local witnesses cover all but mass α+2δ. Each one has
the individual-place movements and each side retains the simultaneous
square-sum estimate.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 5400
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {T : Table Ground} {K : Size} {x d : ℕ} {α τ δ η : ℝ}
    {F : T.Active → Prop} {g : T.Point → ℝ} {B : Finset (RatFunc Ground)}
    {a : RegularFrame T K x α}

def CoveredLocally (a : RegularFrame T K x α) (d : ℕ) (F : T.Active → Prop)
    (g : T.Point → ℝ) (τ δ η : ℝ) :=
  ∃ y : Fin 2 → ↥(sites a.x) → T.Point → ℝ,
    (∀ i, Signed.Result T F (a.f i) g (y i) (singleTests a d i) τ (level τ δ) δ η ∧
      ∀ v p, y i v p ≤ 1) ∧
    mass T.wt (fun r => baseEvent T r ∧ F r ∧ τ ≤ atCore T g r ∧
      ¬∃ i v, level τ δ ≤ atCore T (y i v) r) < α + 2*δ

theorem LocalWitness.combine (work : LocalWitness a d F g τ δ η)
    (low : τ ≤ (α^3/2^16)/4) : CoveredLocally a d F g τ δ η := by
  choose y spec using work
  refine ⟨y,spec,?_⟩
  let fail (r : T.Active) := baseEvent T r ∧ ∀ i, atCore T (a.f i) r < (α^3/2^16)/4
  let miss (i : Fin 2) (r : T.Active) := F r ∧ τ ≤ atCore T (a.f i) r ∧
    τ ≤ atCore T g r ∧ ¬∃ v, level τ δ ≤ atCore T (y i v) r
  have prob : mass T.wt fail < α := a.cover
  have side (i : Fin 2) : mass T.wt (miss i) < δ := (spec i).1.cover
  have union := (mass_union_le T.wt_nn (miss 0) (miss 1)).trans_lt
    (add_lt_add (side 0) (side 1))
  have all := (mass_union_le T.wt_nn fail (fun r => miss 0 r ∨ miss 1 r)).trans_lt
    (add_lt_add prob union)
  rw [two_mul]
  refine lt_of_le_of_lt (mass_mono T.wt_nn ?_) all
  rintro r ⟨tri,fr,gr,none⟩
  by_cases bad : ∀ i, atCore T (a.f i) r < (α^3/2^16)/4
  · exact .inl ⟨tri,bad⟩
  obtain ⟨i,large⟩ := not_forall.mp bad
  have h : miss i r :=
    ⟨fr,low.trans (not_lt.mp large),gr,fun ⟨v,hv⟩ => none ⟨i,v,hv⟩⟩
  fin_cases i
  · exact .inr (.inl h)
  exact .inr (.inr h)

/-- All arithmetic choices precede the regular subevent and g.
The bound d can be any sufficient chart depth. -/
theorem regular_chart (K : Size) (big : primeP ≤ x)
    (ha : (x:ℝ)⁻¹ ≤ α) (ha1 : α ≤ 1)
    (test : T.tests omegaK d) (bd : T.Boundary omegaK d)
    (ex : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card)
    (lim : H 2 K x ≤ d) :
    ∃ a : RegularFrame T K x α,
      ∀ (τ δ η : ℝ), (x:ℝ)⁻¹ ≤ τ → τ ≤ (α^3/2^16)/4 →
      (x:ℝ)⁻¹ ≤ δ → δ ≤ 1 → (x:ℝ)⁻¹ ≤ η →
      ∀ B : Finset (RatFunc Ground), B ⊆ opSet omegaK x →
      (∀ y ∈ B, isSection y) →
      ∀ F : T.Active → Prop, (∀ i, F i → Physical.Cert B (T.colors i)) →
      ∀ g : T.Point → ℝ, FiniteVec T g → 0 ≤ g → rootNorm T g ≤ 1 →
      Moves T g (additiveTests a) (2*workError τ δ (starRate x) η) →
      CoveredLocally a d F g τ δ η := by
  obtain ⟨a⟩ := regular_frame_at K big ha ha1 test bd ex lim
  refine ⟨a,?_⟩
  intro τ δ η st low sd hd1 sη B labels linear F sub g fg ng bg dg
  have pos := (inv_pos.mpr (budget_pos big)).trans_le ha
  have ht1 : τ ≤ 1 := by linarith only [low,pow_le_one₀ pos.le ha1 (n := 3)]
  exact (regular_singletons a big st ht1 sd hd1 sη labels linear
    test ex lim sub fg ng bg dg).combine low

#print axioms LocalWitness.combine
#print axioms regular_chart
end ConcreteF.TriEnergy.Residual.FixedField
