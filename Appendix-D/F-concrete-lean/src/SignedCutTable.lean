import VecClip
import SignedCutBound

/-!
# Signed vectors on the exact action

The same averaging law is used at all places and on every subset.
The squared norm on the full position group bounds the restriction to
the finite core. The coverage estimate is a statement on that core.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy
namespace Signed

variable {k : Type*} [Field k] (T : Table k)
  {A S : Type*} [Fintype A] [Fintype S] {q : A → ℝ} {f : T.Point → ℝ}

def atCore (f : T.Point → ℝ) (i : T.Active) := f (row T T.core i)

def part (c : S → T.Point → ℝ) (C : Cut S) : T.Point → ℝ :=
  ∑ j, if C j then c j else 0

theorem part_apply (c : S → T.Point → ℝ) (C : Cut S) (x : T.Point) :
    part T c C x = cutSum (fun j => c j x) C := by
  rw [part,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases C j <;> rfl

theorem finite_part {c : S → T.Point → ℝ} (hc : ∀ j, FiniteVec T (c j)) (C : Cut S) :
    FiniteVec T (part T c C) := by
  apply finiteVec_sum
  intro j
  cases C j
  · exact finiteVec_zero T
  exact hc j

theorem avg_sum (q : A → ℝ) (s : A → Posn k) (c : S → T.Point → ℝ) :
    avgShift T q s (∑ j, c j) = ∑ j, avgShift T q s (c j) := by
  funext x
  simp only [avgShift,mix,shift,Finset.sum_apply]
  exact wgt_sum _ _

theorem avg_part (q : A → ℝ) (s : A → Posn k) (c : S → T.Point → ℝ) (C : Cut S) :
    avgShift T q s (part T c C) = part T (fun j => avgShift T q s (c j)) C := by
  rw [part,avg_sum,part]
  refine Finset.sum_congr rfl fun j _ => ?_
  funext i
  cases C j <;> simp [avgShift,mix,shift,wgt]

theorem core_sq (hf : FiniteVec T f) :
    wgt T.wt (fun i => atCore T f i ^ 2) ≤ sqNorm T f := by
  have e := T.energyOn_le (fun _ => True) hf.sq_summable
  simpa only [Table.energyOn, flag_true trivial, mul_one, atCore, wgt] using e

theorem core_err (hq : IsLaw q) (s : A → Posn k)
    {c : S → T.Point → ℝ} (hf : FiniteVec T f) (hc : ∀ j, FiniteVec T (c j))
    {ξ : ℝ} (h : rootNorm T (f - ∑ j, c j) ≤ ξ) :
    wgt T.wt (fun i => (atCore T (avgShift T q s f) i -
      ∑ j, atCore T (avgShift T q s (c j)) i)^2) ≤ ξ^2 := by
  have fin := hf.sub (finiteVec_sum T Finset.univ hc)
  have eq := (core_sq T (finiteVec_avgShift T q s fin)).trans
    ((rootNorm_sq _ _).symm.le.trans
      (pow_le_pow_left₀ (rootNorm_nn _ _) ((rootNorm_mix_shift_le T hq s fin).trans h) 2))
  rw [avgShift_sub,avg_sum] at eq
  simpa only [atCore, Pi.sub_apply, Finset.sum_apply] using eq

theorem avg_part_norm (hq : IsLaw q) (s : A → Posn k)
    {c : S → T.Point → ℝ} (hc : ∀ j, FiniteVec T (c j))
    (size : ∀ C, rootNorm T (part T c C) ≤ 1) (C : Cut S) :
    rootNorm T |part T (fun j => avgShift T q s (c j)) C| ≤ 1 := by
  rw [rootNorm_abs, ← avg_part]
  exact (rootNorm_mix_shift_le T hq s (finite_part T hc C)).trans (size C)

theorem total_size (hq : IsLaw q) (s : A → Posn k)
    {c : S → T.Point → ℝ} (hc : ∀ j, FiniteVec T (c j))
    (size : ∑ j, sqNorm T (c j) ≤ 1) :
    ∑ j, sqNorm T |avgShift T q s (c j)| ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) size
  rw [← rootNorm_sq,← rootNorm_sq,rootNorm_abs]
  exact pow_le_pow_left₀ (rootNorm_nn _ _) (rootNorm_mix_shift_le T hq s (hc j)) 2

theorem abs_drift (hf : FiniteVec T f) (g : Posn k) :
    rootNorm T (shift T g |f| - |f|) ≤ rootNorm T (shift T g f - f) := by
  rw [shift_abs]
  exact rootNorm_abs_sub_le T (hf.shift g) hf

/-- The coverage implication from the norm, clipping and comparison tests.
The signed pieces c need only be close to b in the sum. -/
theorem on_table (hq : IsLaw q) (s : A → Posn k) (E : T.Active → Prop)
    {b g : T.Point → ℝ} {c : S → T.Point → ℝ}
    (fb : FiniteVec T b) (fg : FiniteVec T g) (fc : ∀ j, FiniteVec T (c j))
    (nb : 0 ≤ b) (ng : 0 ≤ g) (bb : rootNorm T b ≤ 1) (bg : rootNorm T g ≤ 1)
    {τ L u ε ξ δ : ℝ} (ht : 0 < τ) (hL : 1 ≤ L) (hu : 0 < u)
    (hd : 0 < δ) (hd1 : δ ≤ 1)
    (many : 64 ≤ L*δ*τ^2) (small : 128*(1+L)*ε ≤ δ*τ^2)
    (he : 0 ≤ ε) (eh : 10^5 * ε ≤ u*τ*δ) (hx : 0 ≤ ξ) (xh : 10*ξ ≤ τ/(2*L)*δ)
    (dg : ∀ a, rootNorm T (shift T (s a) g-g) ≤ 2*ε)
    (db : ∀ a, rootNorm T (shift T (s a) (avgShift T q s b)-avgShift T q s b) ≤ 2*ε)
    (err : rootNorm T (b - ∑ j, c j) ≤ ξ)
    (d : Cut S → ℝ) (drift : (𝔼 C, d C ^ 2) ≤ (15 * ε)^2)
    (conflict : ∀ C, d C ≤ u → d (complementCut C) ≤ u →
      mass T.wt (fun i => E i ∧
        τ/(2*L)/32 ≤ |avgShift T q s (part T c C) (row T T.core i)| ∧
        τ/(2*L)/32 ≤ |avgShift T q s (part T c (complementCut C)) (row T T.core i)|)
          ≤ δ/10^6) :
    mass T.wt (fun i => E i ∧ τ ≤ atCore T b i ∧ τ ≤ atCore T g i ∧
        ∀ j, |avgShift T q s (c j) (row T T.core i)| < τ/(2*L)/32) < δ := by
  let a := fun j => atCore T (avgShift T q s (c j))
  have n := (core_sq T fg).trans
    ((rootNorm_sq T g).symm.le.trans (pow_le_one₀ (rootNorm_nn T g) bg))
  have clip := clip_loss T hq s fb fg nb ng bb bg ht hL he many small dg db
  have hL0 : 0 < L := by linarith
  refine signed_cover T.wt T.wt_nn E (atCore T b) (atCore T g) (atCore T (avgShift T q s b))
    a ht hu (by positivity) hd hd1 he eh hx xh n clip
    (core_err T hq s fb fc err) d drift ?_
  intro C hd hd'
  have cst := conflict C hd hd'
  simp only [avg_part,part_apply] at cst
  exact cst

#print axioms avg_part
#print axioms total_size
#print axioms on_table
end Signed
end ConcreteF.TriEnergy
