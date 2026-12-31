import ColorBall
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

def ActiveEstimate (T : Table Ground) : Prop :=
  ∀ {V : Type} [Fintype V] {π : V → PrimeOf Ground} {A : V → T.Active → Prop}
    {p r k : ℕ}, ColorInput T p r k π A → ∀ i j : ℕ, j+1500 ≤ i → i+1000 ≤ k →
      Nonempty (ActiveControl T p r i j π A)

variable {T : Table Ground} {p r k : ℕ} {V : Type} [Fintype V]
    {π : V → PrimeOf Ground} {A : V → T.Active → Prop}

theorem timed (env : Envelope T) (active : ActiveEstimate T)
    (a : ColorInput T p r k π A) (i j : ℕ) (ji : j+9000 ≤ i) (ik : i+1000 ≤ k) :
    Nonempty (BallOutput T r i j π A) := by
  obtain ⟨early⟩ := active a (j+7000) (j+5000) (by omega) (by omega)
  let q := jump 2 early.atTime
  have large : P (E early.atTime) ≤ q :=
    (P_le_jump 0 _).trans (((jump 0).mono (E_le_jump 0 _)).trans (jump_comp (by decide) (by decide)))
  have rq := early.low.trans (((E.grows _).trans (P.grows _)).trans large)
  have pq := ((jump 1000).grows _).trans (a.low.trans rq)
  have big := a.big.trans pq
  have paid : jump (j+3000+1200) q ≤ jump (j+5000) early.atTime :=
    jump_comp (by omega) (by omega)
  have full : jump (j+5000) early.atTime ≤ jump i r :=
    ((jump (j+5000)).mono early.high).trans (jump_comp (by omega) (by omega))
  have endcap := full.trans (jump_order (show i ≤ k by omega) r)
  have room := paid.trans (endcap.trans a.paid)
  obtain ⟨fine⟩ := tags (j+3000) env big room
  obtain ⟨late⟩ := active (fine.colorInput big room a.inj) (j+2000) (j+1) (by omega) (by omega)
  have qr := ((jump 1000).grows _).trans fine.low
  have price := fine.cap.trans paid
  have depth : jump (5+1110) fine.r ≤ jump (j+3000+5) fine.r := jump_order (by omega) _
  obtain ⟨t,lt,cost,⟨g⟩⟩ := affine env 5 a.big le_rfl
    ((jump_order (by decide : 107 ≤ 1000) _).trans (a.low.trans (rq.trans qr)))
    (show loss fine.r ≤ initialRate q from WordEst.inv_mono
      (p100 (big.trans ((jump 1000).grows _))) fine.low)
    (depth.trans (fine.cap.trans room))
  have dd : E (E t) ≤ jump 5 t :=
    (Price.budget (E_le_jump 0 _)).trans (jump_order (by decide) _)
  have fit := dd.trans (cost.trans depth)
  have charged := fit.trans (price.trans endcap)
  have cap := ((E.grows _).trans (E.grows _)).trans (charged.trans a.paid)
  have low := qr.trans late.low
  have nc := big.trans (low.trans ((jump j).grows _))
  have up : jump j late.atTime + 3 ≤ jump (j+1) late.atTime :=
    (Nat.add_le_add le_rfl (by decide : 3 ≤ 9)).trans ((SecondChart.plus_nine (p100 nc)).trans
      ((P_le_jump j _).trans (jump_twice _ _)))
  have upper := ((jump (j+1)).mono late.high).trans
    ((jump_comp (by omega : j+1 < j+3000+5) (by omega)).trans price)
  have count := (Nat.add_le_add le_rfl (by decide : 2 ≤ 3)).trans up
  obtain ⟨e,he,h⟩ := ball env.charts.core a early fine late large (low.trans ((jump j).grows _))
    (count.trans upper) count (up.trans (upper.trans (endcap.trans a.paid))) lt cap fit charged g dd
  exact ⟨⟨late.atTime,rq.trans low,((jump (j+1)).grows _).trans (upper.trans full),
    late.d,late.bound,e,he,h⟩⟩

theorem estimates (env : Envelope T) (active : ActiveEstimate T) : ColorEstimates T where
  ball a := timed env active a
  anchor a i j ji ik := by
    obtain ⟨b⟩ := active a i j (by omega) ik
    exact ⟨b.anchor a.big⟩

#print axioms estimates
end ConcreteF.Windows.Colors
