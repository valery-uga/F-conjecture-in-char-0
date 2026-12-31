import GroupLocked

/-! A bounded witness for the full quadratic group supplies both its
quadratic chart and the linear restriction used in the starred case. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Counts (cutoffDepth)

variable {T : Table Ground} {J : Type} [Fintype J] {t x j0 : ℕ}
open RatFunc (X C)
open ConcreteF.SecondChart
open Horizontal
open Regular
open LinearChild (loss pos Menu active)
open RationalSections.Localization (PrimeOf)
open ConcreteF.TriEnergy.Positive (pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
variable {s w p r k b n : ℕ} {π : J → PrimeOf Ground} {A : J → T.Active → Prop}
variable {i j : ℕ} {m : Menu p} {g : LinearChild.good m}

structure Shared (T : Table Ground) (p r j x : ℕ) (m : Menu p) (g : LinearChild.good m) where
  w : ℕ
  t : ℕ
  qw : fine p ≤ w
  wt : jump 1000 w ≤ t
  tx : E t ≤ x
  τ : ℝ
  level : loss w ≤ τ
  one : τ ≤ 1
  group : GroupPack T t x (j+1410) x (Colors.face m g)
  miss : mass T.wt (missed T m group τ) ≤ loss (fine p)

def SharedEstimate (T : Table Ground) : Prop :=
  ∀ {p r : ℕ}, primeP ≤ p → jump 1000 p ≤ r → ∀ j : ℕ,
    jump (j+2500) r ≤ actionDepth → ∃ x, r ≤ x ∧ x ≤ jump (j+1450) r ∧
      ∀ (m : Menu p) (g : LinearChild.good m), Nonempty (Shared T p r j x m g)

theorem Shared.output (z : Shared T p r j x m g) (env : Envelope T)
    (a : ColorInput T p r k π A) (deep : j+2500 ≤ k)
    (rx : r ≤ x) (high : x ≤ jump (j+1450) r) :
    Nonempty (Colors.Covered T p (jump 24 x) (jump j (jump 24 x)) π A m g) := by
  have room := (jump_order deep r).trans a.paid
  have br := a.big.trans (((jump 1000).grows p).trans a.low)
  have bx := br.trans rx
  have reach : 2*Pack.reach x ≤ jump 24 x :=
    (width_cost (bx.trans ((jump 21).grows _))).2.1.trans
      ((Price.budget le_rfl).trans (jump_order (by decide) _))
  have late := (width_cost (bx.trans (((jump 24).grows _).trans ((jump j).grows _)))).2.2
  have later : jump j (jump 24 x)+1 ≤ jump (j+1410) x :=
    (Nat.add_le_add le_rfl (by decide : 1 ≤ 4)).trans (late.trans
      ((E_le_jump 0 _).trans (jump_comp (by omega : 0 < j+1410) (by omega : j+100 < j+1410) |>.trans' ((jump 0).mono
        (jump_comp (by omega : j < j+100) (by omega : 24 < j+100))))))
  have dep : jump (5+1110) x ≤ jump (j+2500) r :=
    ((jump _).mono high).trans (jump_comp (by omega) (by omega))
  have inner := ((jump (j+1410)).mono high).trans (jump_comp (by omega : j+1410 < j+1451) (by omega))
  have paid : jump 24 (jump (j+1410) x) ≤ jump (j+2500) r :=
    ((jump _).mono inner).trans (jump_comp (by omega) (by omega))
  have fp : primeP ≤ fine p := a.big.trans ((jump 20).grows _)
  have bw := fp.trans z.qw
  have bt := bw.trans (((jump 1000).grows _).trans z.wt)
  have tx := (E.grows _).trans z.tx
  have early : jump 107 (fine p) ≤ x :=
    ((jump 107).mono z.qw).trans ((jump_order (by decide : 107 ≤ 1000) _).trans (z.wt.trans tx))
  have fee : loss x ≤ initialRate z.w :=
    WordEst.inv_mono (p100 (bw.trans ((jump 1000).grows _))) (z.wt.trans tx)
  obtain ⟨b,xb,cost,⟨aff⟩⟩ := affine env 5 a.big ((jump 20).grows _) early fee (dep.trans room)
  have dd : E (E b) ≤ jump 5 b := (Price.budget (E_le_jump 0 _)).trans (jump_order (by decide) _)
  have old := dd.trans (cost.trans (dep.trans (jump_order deep _)))
  have fresh : E (E b) ≤ cutoffDepth (jump (j+1410) x) :=
    (dd.trans cost).trans ((jump_order (by omega : 5+1110 ≤ j+1410) _).trans ((jump 23).grows _))
  have h := match_rows env a z.group rx le_rfl xb z.qw z.wt tx z.level old fresh aff dd z.miss
  refine ⟨⟨Select.place π x,?_,z.t,x,j+1410,bt,z.tx,reach,later,paid.trans room,
    Select.pack z.group a.inj le_rfl,z.τ,(pos bw).trans_le z.level,z.one,?_⟩⟩
  · intro v u hu
    obtain ⟨l,eq,_⟩ := a.high v u hu
    have mem := sites_mono rx l.property
    rw [eq] at mem
    exact if_pos mem
  exact (add_le_add h le_rfl).trans (final_price a.big z.qw z.wt z.level)

theorem from_shared (env : Envelope T) (group : SharedEstimate T) : Colors.PlaceEstimate T := by
  intro V _ π A p r k a i j ji ik
  have deep : j+2500 ≤ k := by omega
  obtain ⟨x,rx,high,f⟩ := group a.big a.low j ((jump_order deep r).trans a.paid)
  refine ⟨⟨jump 24 x,rx.trans ((jump 24).grows _),
    ((jump 24).mono high).trans (jump_comp (by omega) (by omega)),?_⟩⟩
  intro m g
  obtain ⟨z⟩ := f m g
  exact z.output env a deep rx high

#print axioms from_shared
end ConcreteF.Windows.Observe
