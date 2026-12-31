import ObliqueReturn

/-!
# Paying for both returns and the common pole sample

A failed second return costs once per possible first ratio. Only the
partner-frequency bound is charged for each pair of ratios.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TwoCenter (dilation)
open ConcreteF.Child (reps)
open ConcreteF.Oblique (Sample Pair first both painted one_return two_return)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Second.LineTest
set_option maxHeartbeats 1250000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} {b : Second a y}
    {p : b.scales.Draw} {j : TripleIndex} (w : b.LineTest p j)
    {d e : Ground} {g : T.Point → ℝ} {n : ℕ} {τ δ ε : ℝ}

theorem mass_pairs {I J : Type*} [Fintype I] [Fintype J] {w : I → ℝ} (nn : ∀ i, 0 ≤ w i)
    {m : ℝ} (pos : 0 ≤ m) (F : (J × J) → I → Prop)
    (upper : ∀ j, j.1 ≠ j.2 → mass w (F j) ≤ m) :
    mass w (fun i => ∃ j, j.1 ≠ j.2 ∧ F j i) ≤ (Fintype.card J:ℝ)^2*m := by
  let B := fun j i => j.1 ≠ j.2 ∧ F j i
  have cost (j) : mass w (B j) ≤ m := by
    by_cases h : j.1 = j.2
    · simpa [B,h,mass] using pos
    exact (mass_mono nn (fun _ i => i.2)).trans (upper _ h)
  refine (mass_exists_le w nn B).trans ((Finset.sum_le_sum (fun j _ => cost j)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sq]

theorem count_returns (core : Core T) (tight : w.Tight) (k : Bool) (q : Paint)
    (inc : n+2 ≤ w.sampleSize)
    (md : C d ∈ opSet omegaK w.laterInput) (me : C e ∈ opSet omegaK w.laterInput)
    (ep : 0 < ε)
    (R : Sample T g (b.flatChart p j k 0) τ δ n)
    (S : Sample T g (b.flatChart p j k X) τ ε n) :
    mass T.wt (fun i => w.labelled k q d e i ∧ τ ≤ atCore T g i) ≤
      δ + (reps δ τ:ℝ)^2 * (ε + (reps ε τ:ℝ)^2 * (12*b.fee)) := by
  let m := b.flatChart p j k
  let A := fun i => w.labelled k q d e i
  let firstHit := fun r i => A i ∧ τ ≤ atCore T g i ∧ both T m q (R.ratio r) i
  have pos := b.fee_pos
  have forFirst (r : Pair δ τ) (hr : r.1 ≠ r.2) :
      mass T.wt (firstHit r) ≤ ε + (reps ε τ:ℝ)^2 * (12*b.fee) := by
    let B := fun s i => A i ∧ ObliqueFreq.returns (painted T m q i) (R.ratio r) (S.ratio s)
    have last := mass_pairs T.wt_nn (by positivity : 0 ≤ 12*b.fee) B (fun s ne =>
      w.fixed_returns core tight k q inc (R.nz r) (R.diff hr) (S.diff ne)
        (R.cost _ _) (S.cost _ _) md me)
    rw [Fintype.card_fin] at last
    refine (mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn (S.loss (both T m q (R.ratio r))) last)
    rintro i ⟨hi,high,hit⟩
    by_cases a : noReturn T (both T m q (R.ratio r)) (fun v => dilation (m X) (S.v v)) i
    · exact .inl ⟨a,high⟩
    obtain ⟨s,n,v⟩ := two_return (w.pivot_small k) S hit a
    exact .inr ⟨s,n,hi,v⟩
  have hs := mass_pairs T.wt_nn (by positivity : 0 ≤ ε + (reps ε τ:ℝ)^2 * (12*b.fee))
    firstHit forFirst
  rw [Fintype.card_fin] at hs
  refine (mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn (R.loss (Oblique.first T m q)) hs)
  rintro i ⟨hi,high⟩
  have yes : Oblique.first T m q i := hi.2.1.2.2.1
  by_cases a : noReturn T (Oblique.first T m q) (fun v => dilation (m 0) (R.v v)) i
  · exact .inl ⟨a,high⟩
  obtain ⟨r,n,v⟩ := one_return (w.pivot_small k) R yes a
  exact .inr ⟨r,n,hi,high,v⟩

#print axioms count_returns
end ConcreteF.Windows.Second.LineTest
