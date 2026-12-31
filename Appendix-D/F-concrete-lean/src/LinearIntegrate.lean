import LinearRare

open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.Oblique
open ConcreteF.ObliqueFreq (partners returns Sample)
open ConcreteF.Physical (Exit)
open RatFunc (C X)
open ExplicitCurve (E P)
noncomputable section
open ConcreteF.Windows.Second.LineTest
namespace ConcreteF.Windows.Second.RayAnchor
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x y : ℕ} {a : First T x} {b : Second a y}
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.Child (reps)
open ConcreteF.Oblique (Pair first both painted one_return two_return)
open ConcreteF.TwoCenter (dilation)
variable (w : b.RayAnchor) {m : Posn Ground} (ax : LinearChild.Axis m b.rayStart)
    {d e r s : Ground} {L : RayLaw.Law Ground} {g : T.Point → ℝ} {n : ℕ} {τ δ ε : ℝ}

def labelled (m : Posn Ground) (q : Paint) (d e : Ground) (i : T.Active) :=
  w.active i ∧ ObliqueFreq.named T (m) b.rayLast q i ∧
    four (q.val ∘ T.colors i ∘ m) d e

include ax
theorem frequent (core : Core T) (q : Paint) (s : Ground)
    (sm : Sample L w.sampleSize) (mr : C r ∈ opSet omegaK w.laterInput) (nr : r ≠ 1)
    (md : C d ∈ opSet omegaK w.laterInput) (me : C e ∈ opSet omegaK w.laterInput) :
    mass T.wt (fun i => w.labelled m q d e i ∧
      3/4 ≤ L.avg (fun l => flag (partners (q.val ∘ T.colors i ∘ m) r s l))) ≤ 4*b.fee := by
  apply average_cost (w.labelled m q d e)
    (fun i l => partners (q.val ∘ T.colors i ∘ m) r s l)
  intro l mem
  have nz := inv_ne_zero (L.nz _ mem)
  have le : E (E (P w.sampleSize)) ≤ jump 2 w.sampleSize :=
    Price.budget (Price.budget (P_le_jump 0 _))
  have room := (RayStage.prep (Regular.p100 w.sample_big) (by decide : 2 < 10)).trans w.sample_next
  have ml : C l⁻¹ ∈ opSet omegaK w.laterInput := by
    rw [map_inv₀]
    exact opSet_mono _ (by omega : E (E (P w.sampleSize))+1 ≤ _) (opSet_inv (sm.dep _ mem))
  refine (mass_mono T.wt_nn ?_).trans (w.rare ax core q nz ml mr nr md me)
  exact fun _ h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2.2⟩

theorem fixed_returns (core : Core T) (q : Paint)
    {n : ℕ} (inc : n+2 ≤ w.sampleSize)
    (hr : r ≠ 0) (nr : r ≠ 1) (ns : s ≠ 1)
    (mr : C r ∈ opSet omegaK n) (ms : C s ∈ opSet omegaK n)
    (md : C d ∈ opSet omegaK w.laterInput) (me : C e ∈ opSet omegaK w.laterInput) :
    mass T.wt (fun i => w.labelled m q d e i ∧
      returns (q.val ∘ T.colors i ∘ m) r s) ≤ 12*b.fee := by
  have a := Regular.p100 w.sample_big
  obtain ⟨L,sm⟩ := ObliqueFreq.sample a
  have price := w.affine_bound
  have small := ObliqueFreq.four_sharp a (price.trans b.ray_end) (w.pivot_small ax)
    core.tests core.expand q sm w.active (w.excludes core _) (w.excludes core _) inc mr ms hr nr ns
    (by norm_num : (3:ℝ)/4 + 16*(1/64) ≤ 1)
  have cap : n ≤ w.laterInput := (Nat.le_add_right _ _).trans
    (inc.trans (jump_order (by decide : 20 ≤ 40) _))
  have cost := w.frequent ax core q s sm (opSet_mono _ cap mr) nr md me
  refine (mass_mono T.wt_nn ?_).trans
    ((mass_or T.wt_nn small cost).trans (by linarith only [b.fee_star]))
  rintro i ⟨h,rtn⟩
  rcases lt_or_ge (L.avg (fun l => flag (partners (q.val ∘ T.colors i ∘ m)
    r s l))) (3/4) with lo|hi
  · obtain ⟨z,o,x,no⟩ := h.2.1
    exact .inl ⟨h.1,⟨z,o,x,fun ev => no (ev.mono (plane_mono price))⟩,rtn,lo⟩
  exact .inr ⟨h,hi⟩

theorem count_returns (core : Core T) (q : Paint)
    (inc : n+2 ≤ w.sampleSize)
    (md : C d ∈ opSet omegaK w.laterInput) (me : C e ∈ opSet omegaK w.laterInput)
    (ep : 0 < ε)
    (R : Oblique.Sample T g (m 0) τ δ n)
    (S : Oblique.Sample T g (m X) τ ε n) :
    mass T.wt (fun i => w.labelled m q d e i ∧ τ ≤ atCore T g i) ≤
      δ + (reps δ τ:ℝ)^2 * (ε + (reps ε τ:ℝ)^2 * (12*b.fee)) := by
  let A := fun i => w.labelled m q d e i
  let firstHit := fun r i => A i ∧ τ ≤ atCore T g i ∧ both T m q (R.ratio r) i
  have pos := b.fee_pos
  have forFirst (r : Pair δ τ) (hr : r.1 ≠ r.2) :
      mass T.wt (firstHit r) ≤ ε + (reps ε τ:ℝ)^2 * (12*b.fee) := by
    let B := fun s i => A i ∧ ObliqueFreq.returns (painted T m q i) (R.ratio r) (S.ratio s)
    have last := mass_pairs T.wt_nn (by positivity : 0 ≤ 12*b.fee) B (fun s ne =>
      w.fixed_returns ax core q inc (R.nz r) (R.diff hr) (S.diff ne)
        (R.cost _ _) (S.cost _ _) md me)
    rw [Fintype.card_fin] at last
    refine (mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn (S.loss (both T m q (R.ratio r))) last)
    rintro i ⟨hi,high,hit⟩
    by_cases a : noReturn T (both T m q (R.ratio r)) (fun v => dilation (m X) (S.v v)) i
    · exact .inl ⟨a,high⟩
    obtain ⟨s,n,v⟩ := two_return (w.pivot_small ax) S hit a
    exact .inr ⟨s,n,hi,v⟩
  have hs := mass_pairs T.wt_nn (by positivity : 0 ≤ ε + (reps ε τ:ℝ)^2 * (12*b.fee))
    firstHit forFirst
  rw [Fintype.card_fin] at hs
  refine (mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn (R.loss (Oblique.first T m q)) hs)
  rintro i ⟨hi,high⟩
  have yes : Oblique.first T m q i := hi.2.1.2.2.1
  by_cases a : noReturn T (Oblique.first T m q) (fun v => dilation (m 0) (R.v v)) i
  · exact .inl ⟨a,high⟩
  obtain ⟨r,n,v⟩ := one_return (w.pivot_small ax) R yes a
  exact .inr ⟨r,n,hi,high,v⟩

#print axioms count_returns
end ConcreteF.Windows.Second.RayAnchor
