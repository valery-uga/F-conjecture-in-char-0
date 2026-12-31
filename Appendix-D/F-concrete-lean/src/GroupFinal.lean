import GroupOffer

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

theorem Joint.output (z : Joint T p r j m g) (env : Envelope T)
    (a : ColorInput T p r k π A) (deep : j+2500 ≤ k) :
    Nonempty (Colors.Covered T p (atTest j r) (jump j (atTest j r)) π A m g) := by
  have room := (jump_order deep r).trans a.paid
  have br := a.big.trans (((jump 1000).grows p).trans a.low)
  have rx := z.rs.trans z.sx
  obtain ⟨reach,later,paid,dep⟩ := time_bounds br rx z.high
  have fp : primeP ≤ fine p := a.big.trans ((jump 20).grows _)
  have bw := fp.trans z.qw
  have bt := bw.trans (((jump 1000).grows _).trans z.wt)
  have tx := (E.grows _).trans z.tx
  have early : jump 107 (fine p) ≤ z.x :=
    ((jump 107).mono z.qw).trans ((jump_order (by decide : 107 ≤ 1000) _).trans (z.wt.trans tx))
  have fee : loss z.x ≤ initialRate z.w :=
    WordEst.inv_mono (p100 (bw.trans ((jump 1000).grows _))) (z.wt.trans tx)
  obtain ⟨b,xb,cost,⟨aff⟩⟩ := affine env 5 a.big ((jump 20).grows _) early fee (dep.trans room)
  have dd : E (E b) ≤ jump 5 b := (Price.budget (E_le_jump 0 _)).trans (jump_order (by decide) _)
  have old := dd.trans (cost.trans (dep.trans (jump_order deep _)))
  have fresh : E (E b) ≤ cutoffDepth (jump (j+1410) z.x) :=
    (dd.trans cost).trans ((jump_order (by omega : 5+1110 ≤ j+1410) _).trans ((jump 23).grows _))
  have h := match_rows env a z.group z.rs z.sx xb z.qw z.wt tx z.level old fresh aff dd z.miss
  refine ⟨⟨Select.place π z.s,?_,z.t,z.x,j+1410,bt,z.tx,reach,later,paid.trans room,
    Select.pack z.group a.inj z.sx,z.τ,(pos bw).trans_le z.level,z.one,?_⟩⟩
  · intro v u hu
    obtain ⟨l,eq,_⟩ := a.high v u hu
    have mem := sites_mono z.rs l.property
    rw [eq] at mem
    exact if_pos mem
  exact (add_le_add h le_rfl).trans (final_price a.big z.qw z.wt z.level)

theorem from_groups (env : Envelope T) (group : GroupEstimate T) : Colors.PlaceEstimate T := by
  intro V _ π A p r k a i j ji ik
  have deep : j+2500 ≤ k := by omega
  refine ⟨⟨atTest j r,(jump _).grows _,jump_order (by omega : j+1400 ≤ i) _,?_⟩⟩
  intro m g
  obtain ⟨z⟩ := group a.big a.low j ((jump_order deep r).trans a.paid) m g
  exact z.output env a deep

theorem positive (group : ∀ T : Table Ground, Envelope T → GroupEstimate T)
    (arch : ∀ T : Table Ground, Envelope T → ComplexEstimate T) :
    checkProposed = true :=
  Colors.positive (fun T env => from_groups env (group T env)) arch

#print axioms positive
end ConcreteF.Windows.Observe
