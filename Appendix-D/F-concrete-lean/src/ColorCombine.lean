import ColorSurvive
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
variable {T : Table Ground} {p q r j i k n t s l b : ℕ} {V : Type} [Fintype V]
    {π : V → PrimeOf Ground} {A : V → T.Active → Prop}
    {f : ↥(sites t) → T.Point → ℝ}

def rejected (T : Table Ground) (A : T.Active → Prop) (p : ℕ)
    (f : ↥(sites t) → T.Point → ℝ) (v : PrimeOf Ground) (u : T.Active) :=
  A u ∧ ¬ (u.1.val ∈ T.safeOut omegaK actionDepth ∧ sees T p f v u)

theorem combine (core : Core T) (a : ColorInput T p r k π A)
    (early : ActiveControl T p r i j π A) (fine : Tags T q s)
    (late : ActiveControl T q fine.r l b π (fun v => fine.part (π v)))
    (pq : p ≤ q) (qn : q ≤ n) (old : n+2 ≤ jump j early.atTime)
    (new : n+2 ≤ jump b late.atTime) (room : n+3 ≤ actionDepth)
    (lt : fine.r ≤ t) (cap : t ≤ actionDepth) (fit : E (E t) ≤ jump (s+5) fine.r)
    (hf : placed T 1 t (E (E t)) t (initialRate q) f) (v : V)
    {x y z : Pt Ground} (hz : z ∈ points q) (hx : Bdd omegaK n x) (hy : Bdd omegaK n y)
    (near : closePt (π v) (early.d v) x z) (c : closePt (π v) (late.d v) x y) :
    mass T.wt (fun u => A v u ∧ T.colors u (sec x) ≠ 0 ∧
      T.colors u (sec y) ≠ T.colors u (sec x)) ≤
    mass T.wt (rejected T (A v) p f (π v)) + (early.error v + (loss q + loss q)) + late.error v := by
  have big := a.big.trans pq
  have sz := ((mem_points _).mp hz).mono qn
  have sm : small omegaK actionDepth (shift z x) :=
    (small_translation (opSet_sub sz.sec_mem hx.sec_mem)).mono room
  have reg := survive early v (pq.trans qn) old room hx sz near
  have back := reassign core big fine lt cap fit hf (π v) sm
  have price := mass_or T.wt_nn (le_refl (mass T.wt (rejected T (A v) p f (π v))))
    (mass_or T.wt_nn reg back)
  refine transfer late (((jump 1000).grows _).trans fine.low) qn new v hz hx hy c ?_
  refine (mass_mono T.wt_nn ?_).trans price
  rintro u ⟨hu,no⟩
  by_cases ok : u.1.val ∈ T.safeOut omegaK actionDepth ∧ sees T p f (π v) u
  · right
    by_cases cert : Cert (plane p) (T.colors (T.shuffle (shift z x) u))
    · obtain ⟨w,eq,h⟩ := ok.2
      have low : highLevel q ≤ highLevel p :=
        WordEst.inv_mono (p100 (a.big.trans ((jump 200).grows _))) ((jump 200).mono pq)
      exact Or.inr ⟨ok.1,⟨w,eq,low.trans h⟩,cert.mono (plane_mono pq),
        fun hit => no ⟨safe_lower room ok.1,hit⟩⟩
    exact Or.inl ⟨hu,a.regular v u hu,ok.1,cert⟩
  exact Or.inl ⟨hu,ok⟩

#print axioms combine
end ConcreteF.Windows.Colors
