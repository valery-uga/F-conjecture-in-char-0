import ReturnTurns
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

theorem return_affine (core : Core T) (big : primeP ≤ p) (pu : p ≤ u)
    (low : jump 1000 (matchSeed u) ≤ v) (vs : v ≤ s) (sr : s ≤ r)
    (room : r ≤ actionDepth) (dep : rise K (j+14) r ≤ n)
    (a : Affine T p u v n η) (nn : 0 ≤ η) (fee : η+η ≤ ρ)
    (pr : ρ ≤ initialRate (matchSeed u))
    (sub : ∀ k i, B k i → Cert (plane p) (T.colors i))
    (hf : placed T 1 s (E (E r)) r (initialRate (matchSeed u)) f)
    (track : Tracks T B f (loss (matchSeed u)) α) :
    ∃ g, Family T g (lower s (rise K (j+9) (advance2 r)) (advance2 r)) ρ ∧
      Tracks T B g (loss (matchSeed u)) (α+loss u+loss (matchSeed u)) := by
  have hi := big.trans pu
  have um : u ≤ matchSeed u := (jump 610).grows _
  have hm := hi.trans um
  have hv := hm.trans (((jump 1000).grows _).trans low)
  have vr := vs.trans sr
  have high := primeP_prime.pos.trans_le hv
  have up : v ≤ advance2 r := vr.trans ((E.grows _).trans (E.grows _))
  have bound := (piece_depth K j r).2.trans dep
  have both := Matching.union_family T (a.const.lift vs high up bound)
    (a.linear.lift vs high up bound) nn nn
  refine ⟨_,raise_bound both (add_nonneg nn nn) fee,?_⟩
  have h := pad_move vs hv vr ((piece_depth K j r).1.trans dep) nn
    ((le_add_of_nonneg_right nn).trans (fee.trans pr)) a.const
  obtain ⟨_,_,_,_,_,lev⟩ := return_rates hi
  exact tracks_transfer core hm (low.trans vr) room sr one_ne_zero
    ⟨0,1,by simp [RationalSections.LabelHeight.lin]⟩ (opSet_one _ _) hf h sub
    (fun _ q => q.mono (plane_mono (pu.trans um)))
    (WordEst.inv_mono (p100 hm) ((jump 200).grows _)) le_rfl track
    (pad_cover vs (fun _ q => q) lev a.cover)

#print axioms return_affine
end ConcreteF.Windows.Regular
