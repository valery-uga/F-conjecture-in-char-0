import TagFinalStage

/-! Common input to all finite-place color tests. The pieces are disjoint,
and each is covered by the corresponding constant translation witness. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.Windows.Regular (Tags highLevel initialRate)
open ConcreteF.LinearChild (loss pos)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

structure ColorInput (T : Table Ground) (p r k : ℕ) {V : Type} [Fintype V]
    (π : V → PrimeOf Ground) (A : V → T.Active → Prop) where
  big : primeP ≤ p
  low : jump 1000 p ≤ r
  paid : jump k r ≤ actionDepth
  inj : Function.Injective π
  disjoint : ∀ i v w, A v i → A w i → v = w
  regular : ∀ v i, A v i → Cert (plane p) (T.colors i)
  f : ↥(sites r) → T.Point → ℝ
  family : placed T 1 r (jump k r) r (initialRate p) f
  high : ∀ v i, A v i → ∃ l : ↥(sites r), l.val = Sum.inr (π v) ∧ highLevel p ≤ atCore T (f l) i

variable {T : Table Ground} {p r k j x y : ℕ} {V : Type} [Fintype V]
  {π : V → PrimeOf Ground} {A : V → T.Active → Prop}

def Regular.Tags.colorInput (a : Tags T p j) (big : primeP ≤ p)
    (room : jump (j+1200) p ≤ actionDepth) (inj : Function.Injective π) :
    ColorInput T p a.r (j+5) π (fun v => a.part (π v)) where
  big := big
  low := a.low
  paid := a.cap.trans room
  inj := inj
  disjoint _ _ _ h g := inj (a.unique h g)
  regular _ _ h := h.1
  f := a.supply.f
  family := a.supply.const
  high _ _ h := a.at_place h

def Initial.colorInput (o : Initial.Offer T x) (hx : Outer x) (live : Initial.Live o) :
    ColorInput T x (o.w 0) 620000 (fun v : ↥(Initial.labels o) => v.val) (Initial.tag o) := by
  have sr := (E.grows o.s).trans (o.earlier 0)
  have high := o.big.trans sr
  have low := (jump_order (by decide : 1000 ≤ 10000) x).trans (live.1.trans sr)
  have eq : Row.motion (1:RatFunc Ground) = Signed.moveConst := by
    funext t
    simp [Row.motion,Signed.moveConst]
  have a : placed T 1 o.s (jump 620000 (o.w 0)) (o.w 0) (Initial.tolerance x) (Initial.joint o) := by
    unfold placed
    rw [eq]
    exact Initial.synced_motion o live.2
  have price : Initial.tolerance x ≤ initialRate x :=
    WordEst.inv_mono (Regular.p100 (hx.large.trans ((jump 1000).grows x))) (jump_order (by decide) _)
  refine ⟨hx.large,low,(o.cost 0).trans (Initial.long hx),Subtype.val_injective,Initial.unique o,
    fun _ _ h => h.1.2,_,Regular.pad_move sr high le_rfl le_rfl
      (inv_nonneg.mpr (Nat.cast_nonneg _)) price a,?_⟩
  intro v i h
  obtain ⟨l,eq,seen⟩ := Initial.joint_tag o h
  refine ⟨siteMap sr l,eq,?_⟩
  rw [pad_in]
  exact (WordEst.inv_mono (Regular.p100 (hx.large.trans ((jump 3).grows _)))
    (jump_order (by decide : 3 ≤ 200) x)).trans ((Initial.joint_level hx).2.2.trans seen)

structure BallOutput (T : Table Ground) (r i j : ℕ) {V : Type} [Fintype V]
    (π : V → PrimeOf Ground) (A : V → T.Active → Prop) where
  atTime : ℕ
  low : r ≤ atTime
  high : atTime ≤ jump i r
  d : V → ℕ
  bound : ∀ v, 0 < d v ∧ d v ≤ atTime
  error : V → ℝ
  sum : ∑ v, error v ≤ 1/2^900
  move : ∀ v, CongruenceLaw (π v) (d v) omegaK (jump j atTime)
    (Final.cut T.wt (A v)) T.colors (error v)

structure AnchorOutput (T : Table Ground) (p r i j : ℕ) {V : Type} [Fintype V]
    (π : V → PrimeOf Ground) (A : V → T.Active → Prop) where
  atTime : ℕ
  low : r ≤ atTime
  high : atTime ≤ jump i r
  d : V → ℕ
  bound : ∀ v, 0 < d v ∧ d v ≤ atTime
  move : PlaneMovement T omegaK (jump j atTime) A π d (points p)

structure ColorEstimates (T : Table Ground) : Prop where
  ball : ∀ {V : Type} [Fintype V] {π : V → PrimeOf Ground} {A : V → T.Active → Prop}
    {p r k : ℕ}, ColorInput T p r k π A → ∀ i j : ℕ, j+9000 ≤ i → i+1000 ≤ k →
      Nonempty (BallOutput T r i j π A)
  anchor : ∀ {V : Type} [Fintype V] {π : V → PrimeOf Ground} {A : V → T.Active → Prop}
    {p r k : ℕ}, ColorInput T p r k π A → ∀ i j : ℕ, j+9000 ≤ i → i+1000 ≤ k →
      Nonempty (AnchorOutput T p r i j π A)

#print axioms Initial.colorInput
#print axioms Regular.Tags.colorInput
end ConcreteF.Windows
