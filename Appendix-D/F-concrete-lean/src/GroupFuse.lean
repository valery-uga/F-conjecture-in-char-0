import GroupSquarePart

/-! Continuation version of TagMatchData. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict singles)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Bdd Good sec)
open ConcreteF.TwoCenter (dilation)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {p u b r j : ℕ} {η : ℝ}
    {B : T.Active → Prop} {x y z : Pt Ground}
open ConcreteF.Windows.Observe
open RatFunc (X C)
variable {w n s : ℕ}
variable {d : ℕ} {h : Good x y z}

theorem MatchDataTail.fuse (a : MatchDataTail K T B h u d r (j+9))
    (core : Core T) (big : primeP ≤ p) (le : p ≤ u) (later : jump 1010 u ≤ b)
    (bd : jump 5 b ≤ d) (low : rowCost d ≤ r) (room : r ≤ actionDepth)
    (hy : Bdd omegaK p y) (hz : Bdd omegaK p z) (sub : ∀ i, B i → Cert (plane p) (T.colors i))
    (v : Piece T B u b r (fun i => axisSet (baseAt y) i.val (rise K (j+14) r) (loss r)))
    (w : Piece T B u b r (lower r (rise K (j+9) (advance2 r)) (advance2 r)))
    (l : Piece T B u b r (singles (Row.motion (X^2)) (sites r) (rise K (j+14) r) r)) :
    ∃ f : ↥(sites r) → T.Point → ℝ,
      Family T f (fun i => Observe.tests false false i.val (rise K j (advance5 r)) (loss (advance5 r))) (4*loss b) ∧
      mass T.wt (emptyAt T B f (loss (advance2 (jump 210 u)))) ≤ 144*loss u := by
  have hi := big.trans le
  have b0 := (jump 5).grows b
  have db := b0.trans bd
  have ud := later.trans db
  have dd := ((jump 1010).grows u).trans ud
  have dr := ((jump 160).grows d).trans low
  have paid := (rates4 hi later bd).1
  have dn := pos (hi.trans dd)
  obtain ⟨g,fg,cg⟩ := a.locked K core big le dd low room le_rfl hy hz sub
  have small : 2*loss d ≤ loss (budget3 b) := by linarith only [paid,dn]
  have gt := raise_bound fg (by positivity) small
  have step : loss (jump 210 u) ≤ scalarLevel u :=
    WordEst.inv_mono (p100 (hi.trans ((jump 129).grows _))) (jump_order (by decide) _)
  have pc : Parts K T (a.assigned K) y z j (jump 210 u) b r (34*loss u) :=
    ⟨g,v.f,w.f,l.f,gt,v.family,w.family,l.family,
      cg.weaken (fun _ _ h => h) step le_rfl,
      v.assigned K a core big le ud dr room sub,w.assigned K a core big le ud dr room sub,
      l.assigned K a core big le ud dr room sub⟩
  have ub := hi.trans ((jump 210).grows _)
  have high := (Price.budget (le_refl (jump 210 u))).trans
    ((jump_order (by decide : 211 ≤ 1010) u).trans later)
  have late : E (advance2 b) ≤ r := (Price.budget (Price.budget (E_le_jump 0 b))).trans
    ((jump_order (by decide : 2 ≤ 5) b).trans (bd.trans dr))
  have pr := (le.trans dd).trans dr
  have dep : p+2 ≤ r := (Nat.add_le_add le (by decide : 2 ≤ 9)).trans
    ((SecondChart.plus_nine (p100 hi)).trans ((P_le_jump 1010 _).trans (ud.trans dr)))
  obtain ⟨f,hf,mf⟩ := assemble pc ub high late (hy.mono pr)
    (opSet_mono _ dep (sideM_mem hy hz))
  have fee : loss (jump 210 u) ≤ loss u := WordEst.inv_mono (p100 hi) ((jump 210).grows _)
  refine ⟨f,hf,(mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn a.cf mf).trans
    (by linarith only [fee]))⟩
  rintro i ⟨on,no⟩
  by_cases hit : ∃ v, directionLevel u ≤ atCore T (a.f v) i
  · obtain ⟨v,hv⟩ := hit
    exact Or.inr ⟨v,⟨on,hv⟩,lt_of_not_ge fun h => no ⟨v,h⟩⟩
  exact Or.inl ⟨on,hit⟩

#print axioms MatchDataTail.fuse
end ConcreteF.Windows.Regular
