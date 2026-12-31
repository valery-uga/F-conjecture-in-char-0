import ObliqueRare

/-!
# Integrating partner exclusion against the affine sample

The number of atoms never multiplies the error. The lower probability
three quarters on a good row turns the loss 3ε into at most 4ε.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.Oblique
open ConcreteF.ObliqueFreq (partners returns Sample)
open ConcreteF.Physical (Exit)
open RatFunc (C X)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Second.LineTest
set_option maxHeartbeats 1350000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} {b : Second a y}
    {p : b.scales.Draw} {j : TripleIndex} (w : b.LineTest p j)
    {d e r s : Ground} {L : RayLaw.Law Ground} {k : Bool} {q : Paint}

theorem average_cost (B : T.Active → Prop) (A : T.Active → Ground → Prop) {δ : ℝ}
    (each : ∀ l ∈ L.support, mass T.wt (fun i => B i ∧ A i l) ≤ 3*δ) :
    mass T.wt (fun i => B i ∧ 3/4 ≤ L.avg (fun l => flag (A i l))) ≤ 4*δ := by
  let F := fun i => B i ∧ 3/4 ≤ L.avg (fun l => flag (A i l))
  have point (i) : flag (F i)*(3/4) ≤ L.avg (fun l => flag (B i ∧ A i l)) := by
    by_cases h : F i
    · rw [flag_true h,one_mul]
      simpa only [h.1,true_and] using h.2
    rw [flag_false h,zero_mul]
    exact L.avg_nonneg fun _ _ => flag_nn _
  have up := wgt_mono T.wt_nn point
  rw [wgt_mul,show (fun i => L.avg (fun l => flag (B i ∧ A i l))) =
    (fun i => wgt L.p (fun l => flag (B i ∧ A i l.val))) from rfl,
    TriEnergy.swap T.wt L.p (fun i l => flag (B i ∧ A i l.val))] at up
  have small : mass T.wt F * (3/4) ≤ 3*δ :=
    up.trans (L.law.le (fun l => each l.val l.property))
  change mass T.wt F ≤ _
  linarith only [small]

def labelled (k : Bool) (q : Paint) (d e : Ground) (i : T.Active) :=
  w.active i ∧ ObliqueFreq.named T (b.flatChart p j k) b.lastDepth q i ∧
    four (q.val ∘ T.colors i ∘ b.flatChart p j k) d e

theorem frequent (core : Core T) (tight : w.Tight) (k : Bool) (q : Paint) (s : Ground)
    (sm : Sample L w.sampleSize) (mr : C r ∈ opSet omegaK w.laterInput) (nr : r ≠ 1)
    (md : C d ∈ opSet omegaK w.laterInput) (me : C e ∈ opSet omegaK w.laterInput) :
    mass T.wt (fun i => w.labelled k q d e i ∧
      3/4 ≤ L.avg (fun l => flag (partners (q.val ∘ T.colors i ∘ b.flatChart p j k) r s l))) ≤ 4*b.fee := by
  apply average_cost (w.labelled k q d e)
    (fun i l => partners (q.val ∘ T.colors i ∘ b.flatChart p j k) r s l)
  intro l mem
  have nz := inv_ne_zero (L.nz _ mem)
  have le : E (E (P w.sampleSize)) ≤ jump 2 w.sampleSize :=
    Price.budget (Price.budget (P_le_jump 0 _))
  have room := (RayStage.prep (Regular.p100 w.sample_big) (by decide : 2 < 10)).trans w.sample_next
  have ml : C l⁻¹ ∈ opSet omegaK w.laterInput := by
    rw [map_inv₀]
    exact opSet_mono _ (by omega : E (E (P w.sampleSize))+1 ≤ _) (opSet_inv (sm.dep _ mem))
  refine (mass_mono T.wt_nn ?_).trans (w.rare core tight k q nz ml mr nr md me)
  exact fun _ h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2.2⟩

theorem fixed_returns (core : Core T) (tight : w.Tight) (k : Bool) (q : Paint)
    {n : ℕ} (inc : n+2 ≤ w.sampleSize)
    (hr : r ≠ 0) (nr : r ≠ 1) (ns : s ≠ 1)
    (mr : C r ∈ opSet omegaK n) (ms : C s ∈ opSet omegaK n)
    (md : C d ∈ opSet omegaK w.laterInput) (me : C e ∈ opSet omegaK w.laterInput) :
    mass T.wt (fun i => w.labelled k q d e i ∧
      returns (q.val ∘ T.colors i ∘ b.flatChart p j k) r s) ≤ 12*b.fee := by
  have a := Regular.p100 w.sample_big
  obtain ⟨L,sm⟩ := ObliqueFreq.sample a
  have price := w.affine_bound tight
  have small := ObliqueFreq.four_sharp a (price.trans b.end_price) (w.pivot_small k)
    core.tests core.expand q sm w.active (w.excludes core _) (w.excludes core _) inc mr ms hr nr ns
    (by norm_num : (3:ℝ)/4 + 16*(1/64) ≤ 1)
  have cap : n ≤ w.laterInput := (Nat.le_add_right _ _).trans
    (inc.trans (jump_order (by decide : 20 ≤ 40) _))
  have cost := w.frequent core tight k q s sm (opSet_mono _ cap mr) nr md me
  refine (mass_mono T.wt_nn ?_).trans
    ((mass_or T.wt_nn small cost).trans (by linarith only [b.fee_star]))
  rintro i ⟨h,rtn⟩
  rcases lt_or_ge (L.avg (fun l => flag (partners (q.val ∘ T.colors i ∘ b.flatChart p j k)
    r s l))) (3/4) with lo|hi
  · obtain ⟨z,o,x,no⟩ := h.2.1
    exact .inl ⟨h.1,⟨z,o,x,fun ev => no (ev.mono (plane_mono price))⟩,rtn,lo⟩
  exact .inr ⟨h,hi⟩

#print axioms fixed_returns
end ConcreteF.Windows.Second.LineTest
