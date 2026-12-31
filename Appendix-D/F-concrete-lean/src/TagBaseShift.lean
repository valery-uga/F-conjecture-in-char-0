import TagAdaptiveKeep

/-! The full base translation witness used to enlarge each of the two place families. -/
open scoped Classical
open RationalSections.LabelHeight (sub sub_const)
open ExplicitCurve (H E P Size)
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.Windows
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p u b : ℕ} {α η : ℝ}

theorem base_window (core : Core T) (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b)
    (K : Size) (la : LinearChild.loss u ≤ α) (ha : α ≤ 1)
    (el : LinearChild.loss b ≤ η) (he : η ≤ 1) (room : H 8 K b ≤ actionDepth) :
    ∃ r, b ≤ r ∧ K r ≤ H 8 K b ∧ ∃ g : T.Point → ℝ, UnitVector T g ∧
      Across T g baseShift (sites r) (r:ℝ)⁻¹ (K r) η ∧
      mass T.wt (fun i => Cert (plane p) (T.colors i) ∧
        g (row T T.core i) < (E u:ℝ)⁻¹) ≤ α := by
  have h := big.trans (le.trans later)
  have dr := (Rate.small h el).grow (by decide : 0 ≤ 1)
  have cost := LinearChild.pay K big (le.trans later)
  have q := full_payment big (le.trans later)
    ((WordEst.inv_mono (p100 (big.trans le)) later).trans la) ha dr he
  have hi : H 6 K (E b) ≤ H 8 K b :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ 16).trans cost)
  obtain ⟨c,ac,kc,g,hg,joint,cover⟩ := Pencil.prepared K q core.tests core.expand (hi.trans room)
  have axes := (TriEnergy.Pencil.axes joint).2.1
  have price := Pencil.width_paid q.range.degree (q.range.input.trans ac)
    (q.first.trans ac) (q.next.trans ac)
  have kd := ExplicitCurve.pays_call (H 2) K (E c)
  refine ⟨E c,(E.grows _).trans (ac.trans (E.grows _)),kd.trans (kc.trans hi),g,hg,
    axes.weaken (sites_mono (E.grows c)) price kd le_rfl,?_⟩
  exact (mass_mono T.wt_nn (fun _ i =>
    ⟨i.1,i.2.trans_le (threshold_rate big le la ha)⟩)).trans cover

theorem comm_base (a b : Ground) : Commute (Signed.moveConst a) (baseShift b) := by
  ext1 x
  change RatFunc.C a + sub 1 b x = sub 1 b (RatFunc.C a + x)
  rw [map_add,sub_const]

#print axioms base_window
end ConcreteF.Windows.Regular
