import JointCombine
import VecClipRecurrence
import NetAccounting

/-!
# Counting two successive returns

The first event may depend on the side vector. The second return is
tested separately for every ordered pair of first samples. No cost
depends on the size of the second set of samples.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.JointWindow
noncomputable section
namespace ConcreteF.ChildSide
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500

variable {T : Table Ground} {f g : T.Point → ℝ} {S : Places}
    {D : Groundˣ → Posn Ground} {v τ β ε η δ b : ℝ}
    {d N L : ℕ}

theorem unit_shift (hf : UnitVector T f) (a : Posn Ground) :
    UnitVector T (shift T a f) :=
  ⟨hf.finite.shift a,shift_nonneg T a hf.nn,fun _ => hf.upper _,
    (rootNorm_shift T _ _).trans_le hf.norm⟩

theorem near_shift (dr : Near T f D S v d ε) (a : Posn Ground) :
    Near T (shift T a f) (fun r => a*D r*a⁻¹) S v d ε := by
  intro r hr
  rw [←shift_mul,inv_mul_cancel_right,shift_mul,rootNorm_shift_sub]
  exact dr r hr

theorem no_return (hN : 0 < N) (E : T.Active → Prop) (a : Fin N → Posn Ground)
    (hg : UnitVector T g) (hb : 0 < b)
    (budget : (ε+(Real.sqrt (N:ℝ))⁻¹)^2/b^2 ≤ δ)
    (move : ∀ j, rootNorm T (shift T (a j) g-g) ≤ ε) :
    mass T.wt (fun i => noReturn T E a i ∧ b ≤ atCore T g i) ≤ δ := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have h := noReturn_le T E a hg.finite hg.norm hb move
  rw [Fintype.card_fin] at h
  exact h.trans budget

theorem second_return {U : Ground → Posn Ground} {a : Posn Ground}
    (p : Pair U D (fun r => a*D r*a⁻¹)) (hp : Valid β τ η) (hs : S.Nonempty)
    (h0 : 0 < v) (h1 : v ≤ 1) (hf : UnitVector T f)
    (df : Near T f D S v (JointWindow.budget β τ η d) (input β τ η))
    (hL : 0 < L) (size : (η+(Real.sqrt (L:ℝ))⁻¹)^2/(JointWindow.level β τ)^2 ≤ β)
    (y : Fin L → Ground) (hy : ∀ j, y j ∈ addWin S (shrink β τ η v) d)
    (E F : T.Active → Prop) (bad : ∀ i, F i → noReturn T E (U ∘ y) i) :
    mass T.wt (fun i => F i ∧ τ ≤ atCore T f i ∧ τ ≤ atCore T (shift T a f) i) ≤ 2*β := by
  obtain ⟨w,hw⟩ := combine p hp hs h0 h1 hf (unit_shift hf _) df (near_shift df _)
  have ret := no_return hL E (U ∘ y) hw.unit hp.level_pos size
    (fun j => hw.translate _ (hy j))
  rw [two_mul]
  refine le_trans (mass_mono T.wt_nn ?_) (mass_or T.wt_nn hw.covered.le ret)
  rintro i ⟨hi,hl,hr⟩
  rcases lt_or_ge (atCore T w i) (JointWindow.level β τ) with low|high
  · exact .inl ⟨hl,hr,low⟩
  exact .inr ⟨bad i hi,high⟩

theorem first_return (hN : 0 < N) (a : Fin N → Posn Ground)
    (hg : UnitVector T g) (hb : 0 < b)
    (budget : (ε+(Real.sqrt (N:ℝ))⁻¹)^2/b^2 ≤ δ)
    (move : ∀ j, rootNorm T (shift T (a j) g-g) ≤ ε)
    (F : T.Active → Prop) (pos : 0 ≤ β)
    (second : ∀ j l, j ≠ l →
      mass T.wt (fun i => F i ∧ τ ≤ atCore T f i ∧
        τ ≤ atCore T (shift T (a j * (a l)⁻¹) f) i) ≤ 2*β) :
    mass T.wt (fun i => F i ∧ b ≤ atCore T g i ∧ τ ≤ atCore T f i) ≤
      δ + (N:ℝ)^2*(2*β) := by
  let E (i : T.Active) := τ ≤ atCore T f i
  let B (p : Fin N × Fin N) (i : T.Active) :=
    p.1 ≠ p.2 ∧ F i ∧ E i ∧ τ ≤ atCore T (shift T (a p.1 * (a p.2)⁻¹) f) i
  have each (p : Fin N × Fin N) : mass T.wt (B p) ≤ 2*β := by
    by_cases h : p.1 = p.2
    · simpa [B,h,mass,flag] using (show 0 ≤ (2:ℝ)*β by positivity)
    exact (mass_mono T.wt_nn (fun _ hi => hi.2)).trans (second _ _ h)
  have upper := (mass_exists_le T.wt T.wt_nn B).trans
    (Finset.sum_le_sum (fun j _ => each j))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,← sq] at upper
  refine le_trans (mass_mono T.wt_nn ?_)
    (mass_or T.wt_nn (no_return hN E a hg hb budget move) upper)
  rintro i ⟨hi,hg',hf'⟩
  by_cases h : noReturn T E a i
  · exact .inl ⟨h,hg'⟩
  right
  unfold noReturn at h
  push Not at h
  obtain ⟨j,l,ne,r,hr,eq⟩ := h hf'
  refine ⟨(j,l),ne,hi,hf',?_⟩
  change τ ≤ shift T (a j*(a l)⁻¹) f (row T T.core i)
  rw [shift,mul_inv_rev,inv_inv,eq]
  exact hr

theorem side_count {f : Fin 2 → T.Point → ℝ} {W F : T.Active → Prop}
    (miss : mass T.wt (fun i => W i ∧ ∀ j, atCore T (f j) i < τ) < δ)
    (one : ∀ j, mass T.wt (fun i => F i ∧ b ≤ atCore T g i ∧ τ ≤ atCore T (f j) i)
      ≤ δ + (N:ℝ)^2*(2*β))
    (cost : 2*(N:ℝ)^2*β ≤ δ) :
    mass T.wt (fun i => W i ∧ F i ∧ b ≤ atCore T g i) ≤ 5*δ := by
  have h := mass_or T.wt_nn miss.le (mass_or T.wt_nn (one 0) (one 1))
  refine le_trans (mass_mono T.wt_nn ?_) (h.trans (by linarith))
  rintro i ⟨wi,fi,bi⟩
  by_cases q : ∀ j, atCore T (f j) i < τ
  · exact .inl ⟨wi,q⟩
  obtain ⟨j,hj⟩ := not_forall.mp q
  fin_cases j
  · exact .inr (.inl ⟨fi,bi,not_lt.mp hj⟩)
  exact .inr (.inr ⟨fi,bi,not_lt.mp hj⟩)

#print axioms second_return
#print axioms first_return
#print axioms side_count
end ConcreteF.ChildSide
