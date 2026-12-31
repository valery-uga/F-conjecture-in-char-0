import ReturnAffine
open RationalSections.LabelHeight (isSection)

/-! The second localized direction keeps the same constant-motion tests. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (atCore workPrecision workError)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.TwoCenter (dilation)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1150000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x r s w : ℕ} {τ δ η ρ : ℝ}
  {f : ↥(sites s) → T.Point → ℝ} {g : T.Point → ℝ} {h z : RatFunc Ground}
variable {u b : ℕ} {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {A : T.Active → Prop} {α β : ℝ}

variable {j : ℕ} (K : Size)

open ConcreteF.SecondChart (Good Bdd gT sec)
variable {a y c : Pt Ground} {j : ℕ}

open Observe
variable {d n l : ℕ}
variable {q t e : ℕ} {B : ↥(sites s) → T.Active → Prop}

open ConcreteF.TriEnergy.Positive (Family singles)
open RatFunc (X)
variable {v : ℕ}

def marked (T : Table Ground) (A : T.Active → Prop) (u : ℕ)
    (f : ↥(sites s) → T.Point → ℝ) (k : ↥(sites s)) (i : T.Active) :=
  A i ∧ commonLevel u ≤ atCore T (f k) i

theorem side_aligned
    (side : JoinedSide T A y c act D s w d (seedOne u) (seedTwo u) b e (45*loss u))
    (core : Core T) (big : primeP ≤ p) (pu : p+3 ≤ u)
    (low : jump 1000 (matchSeed u) ≤ e) (eb : e ≤ b) (er : e ≤ r)
    (room : r ≤ actionDepth) (sr : s ≤ r) (wr : w ≤ r) (dep : E (E r) ≤ d)
    (h : Good a y c) (hy : Bdd omegaK p y) (hc : Bdd omegaK p c)
    (hf : placed T (sec c-sec y) s (E (E r)) r (initialRate (matchSeed u)) f)
    (cert : ∀ i, A i → Cert (plane p) (T.colors i)) :
    Tracks T (marked T A u f) side.second.f (loss (matchSeed u)) (100*loss u) := by
  have hi := big.trans (by omega : p ≤ u)
  have um : u ≤ matchSeed u := (jump 610).grows _
  have hm := hi.trans um
  obtain ⟨_,_,l2,l1,l0,_⟩ := return_rates hi
  have track : Tracks T (marked T A u f) f (loss (matchSeed u)) 0 := by
    have pos : ∀ i, ¬∃ k, marked T A u f k i ∧ atCore T (f k) i < loss (matchSeed u) :=
      fun _ ⟨_,on,no⟩ => no.not_ge (l0.trans on.2)
    simp [Tracks,mass,pos]
  have lin : isSection (sec c-sec y) := by
    refine ⟨c.1-y.1,c.2-y.2,?_⟩
    simp only [sec,RationalSections.LabelHeight.lin,map_sub]
    ring
  have dir := opSet_mono _ ((pu.trans um).trans ((jump 200).grows _)) (SecondChart.side_mem hy hc)
  have hit := side.follow core hm low eb er room sr wr dep (sub_ne_zero.mpr h.sec_ne.2.2)
    lin dir hf (fun _ _ z => z.1) (fun i z => (cert i z).mono
      (plane_mono ((by omega : p ≤ u).trans um))) (WordEst.inv_mono (p100 hm) ((jump 200).grows _))
    l1 l2 track
  have e1 : loss (seedOne u) ≤ loss u := WordEst.inv_mono (p100 hi) ((jump 590).grows _)
  have e2 : loss (seedTwo u) ≤ loss u := WordEst.inv_mono (p100 hi) ((jump 600).grows _)
  have e3 : loss (matchSeed u) ≤ loss u := WordEst.inv_mono (p100 hi) um
  exact hit.trans (by linarith only [e1,e2,e3,pos hi])

#print axioms side_aligned
end ConcreteF.Windows.Regular
