import ColorRetag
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

theorem reassign (core : Core T) (big : primeP ≤ p) (a : Tags T p j)
    (le : a.r ≤ r) (room : r ≤ actionDepth) (fit : E (E r) ≤ jump (j+5) a.r)
    (hf : placed T 1 r (E (E r)) r (initialRate p) f) (v : PrimeOf Ground)
    {h : RatFunc Ground} (sm : small omegaK actionDepth (translation h)) :
    mass T.wt (fun u => u.1.val ∈ T.safeOut omegaK actionDepth ∧ sees T p f v u ∧
      Cert (plane p) (T.colors (T.shuffle (translation h) u)) ∧
      ¬a.part v (T.shuffle (translation h) u)) ≤ loss p + loss p := by
  have b := retag core big a le room fit (hf.push (translation_chart h)) v
  rw [← T.shuffle_mass (translation h)] at b
  refine (mass_mono T.wt_nn ?_).trans b
  rintro u ⟨safe,⟨l,eq,high⟩,reg,no⟩
  refine ⟨reg,⟨l,eq,?_⟩,no⟩
  rw [back_value sm _ _ (by rwa [T.back_shuffle]),T.back_shuffle]
  exact high

theorem safe_lower (le : d ≤ actionDepth) {u : T.Active}
    (safe : u.1.val ∈ T.safeOut omegaK actionDepth) :
    u.1.val ∈ T.safeOut omegaK d := by
  rw [Table.safeOut,Finset.mem_filter] at safe ⊢
  exact ⟨safe.1,fun g hg => safe.2 g (pool_mono _ le hg)⟩

#print axioms reassign
end ConcreteF.Windows.Colors
