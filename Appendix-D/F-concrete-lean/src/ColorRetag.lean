import ColorRefresh
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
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
variable {T : Table Ground} {p r j d : ℕ} {f : ↥(sites r) → T.Point → ℝ}

theorem translation_chart (h : RatFunc Ground) : Charts (translation h) 1 := by
  intro u
  ext1 z
  simp only [Equiv.Perm.mul_apply,Row.motion,Signed.moveConst,translation_apply,mul_one]
  ring

theorem retag (core : Core T) (big : primeP ≤ p) (a : Tags T p j)
    (le : a.r ≤ r) (room : r ≤ actionDepth) (fit : E (E r) ≤ jump (j+5) a.r)
    (hf : placed T 1 r (E (E r)) r (initialRate p) f) (v : PrimeOf Ground) :
    mass T.wt (fun u => Cert (plane p) (T.colors u) ∧ sees T p f v u ∧ ¬a.part v u)
      ≤ loss p + loss p := by
  have low := a.low.trans le
  have high := big.trans (((jump 1000).grows _).trans a.low)
  have c := color_conflict core big low room
    (a.supply.const.lift le (primeP_prime.pos.trans_le high) le fit) hf
  refine le_trans (mass_mono T.wt_nn ?_) (mass_or T.wt_nn a.supply.cover c)
  rintro u ⟨reg,⟨l,hl,hf'⟩,no⟩
  by_cases e : ∃ m, a.high u m
  · refine Or.inr ⟨reg,siteMap le e.choose,l,?_,?_,hf'⟩
    · intro eq
      exact no ⟨reg,e,show (siteMap le e.choose).val = _ by rw [eq]; exact hl⟩
    rw [pad_in]
    exact e.choose_spec
  exact Or.inl ⟨reg,e⟩

#print axioms retag
end ConcreteF.Windows.Colors
