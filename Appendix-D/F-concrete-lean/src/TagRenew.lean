import TagFresh

/-! Late changes of tolerance retain the finite labels, except on a single small set. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Initial
set_option maxHeartbeats 480000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x t j : ℕ} (o : Offer T x)

def Live := jump 10000 x ≤ o.s ∧ Synced o

theorem renew (core : Core T) (hx : Outer x) (live : Live o)
    (early : o.w 0 ≤ t) (late : jump (j+8) t ≤ jump 620000 (o.w 0)) (hj : 1 ≤ j) :
    ∃ g : Fresh T x t j, mass T.wt (fun i => ¬matched o g.f i) ≤ 2*allowance := by
  have len := live.1.trans (((E.grows _).trans (o.earlier 0)).trans early)
  have le := ((jump 10000).grows x).trans len
  obtain ⟨g⟩ := new_family core hx le (late.trans ((o.cost 0).trans (long hx)))
  have dep : E (E g.r) ≤ jump j g.r :=
    (Price.budget (E_le_jump 0 g.r)).trans (jump_order hj _)
  have ab : 0 < g.r := primeP_prime.pos.trans_le (hx.large.trans (le.trans g.low))
  have fam : placed T 1 g.r (E (E g.r)) g.r (tolerance x) g.f := by
    have low := WordEst.inv_mono (Regular.p100 (hx.large.trans ((jump 10000).grows x))) len
    obtain ⟨r,hr,dr⟩ := g.family.motion
    refine ⟨g.family.finite,g.family.pos,g.family.size,
      r,hr.trans (pow_le_pow_left₀ (inv_nonneg.mpr (Nat.cast_nonneg _)) low _),?_⟩
    intro i v hv
    exact dr i v (Signed.add_mono _ _ dep ab le_rfl hv)
  exact ⟨g,refresh o core hx live.2 (early.trans g.low) (dep.trans (g.cap.trans late))
    (len.trans g.low) fam (g.cover.trans (by norm_num [loss,allowance]))⟩

#print axioms renew
end ConcreteF.Windows.Initial
