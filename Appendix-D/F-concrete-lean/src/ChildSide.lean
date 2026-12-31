import ChildSideMove
import ChildMarkers
import ChildMotionPair

/-!
# The nonhorizontal markers of the child triangle

The base witness and its window are given on the original table.
The two child side witnesses are constructed on the translated core.
A success identifies a nonzero bounded scalar with the color of X at
X+s. This single label supplies off-side markers for both child sides.
-/
open scoped Classical
open ExplicitCurve (E H P)
open ConcreteF.Final ConcreteF.Child ConcreteF.JointWindow
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.Pencil (frame frameRow frame_mass frame_tests frame_size frame_colors)
open ConcreteF.Motions (small)
noncomputable section
namespace ConcreteF.ChildSide
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {δ b : ℝ} {A p u d : ℕ}
    {c : Ground} {m : Posn Ground} {g : T.Point → ℝ}

theorem normalized (B : Fin 4)
    (big : primeP ≤ A) (parent : primeP ≤ p)
    (pos : 0 < δ) (top : δ ≤ 1) (bp : 0 < b)
    (many : reps δ b ≤ P p) (few : count δ b ≤ P A) (len : length δ b ≤ A)
    (hc : c ≠ 0) (ho : c ≠ 1) (cm : RatFunc.C c ∈ opSet omegaK u)
    (hg : UnitVector T g)
    (dg : Near T g (base c) (sites p) (width p) (E p+1) (rate δ b))
    (cov : Covered T K A (H 1 K A) (baseEvent T) (pairM Ground) (pairC Ground)
      δ (needed δ b/4)) :
    mass T.wt (fun i => baseEvent T i ∧ missing T (depth A p u) B i ∧
      b ≤ atCore T g i) ≤ 5*δ := by
  obtain ⟨valid,cost⟩ := params pos top bp
  obtain ⟨a,x,aa,ax',lim,f,hit,all⟩ := cov
  have ax := (E.grows a).trans ax'
  have ba := big.trans aa
  obtain ⟨y,inj,mem⟩ := additive big aa ax few len
  obtain ⟨r,ir,mr⟩ := samples_mul parent (samples_cap p) (samples_width parent) many
  have mv (j) := dg _ (mr j)
  refine side_count (f:=f) (τ:=tau δ) hit (fun edge => ?_) cost
  refine first_return (reps_pos pos bp) (fun i => base c (r i)) hg bp
    (returns_bound pos top bp) mv _ valid.pos.le ?_
  intro j l ne
  let q := r j * (r l)⁻¹
  have hn : q ≠ 1 := fun eq => ne (ir (mul_inv_eq_one.mp eq))
  have qm : RatFunc.C q.val ∈ opSet omegaK (E p+3) :=
    ratio_mem (atMul.mp (mr j)).1 (atMul.mp (mr l)).1
  have idn : base c (r j) * (base c (r l))⁻¹ = base c q := by
    rw [← base_inv,← base_mul]
  simp only [idn]
  obtain ⟨ff,nn,up,norm,_,move⟩ := all edge
  have sites' : (sites a).Nonempty := by
    obtain ⟨l,hl⟩ := Classical.choice (inferInstance : Nonempty ↥(sites a))
    exact ⟨l,hl⟩
  refine one_ratio turn_pair edge B hc ho hn cm qm lim valid sites' (width_pos ba)
    ((width_small ba).le.trans (by norm_num)) ⟨ff,nn,up,norm⟩ ?_ inj mem
  intro v hv
  have cap := pay_budget (ba.trans ax) (len.trans (aa.trans ax))
  exact (move v (extra_mono cap hv)).trans_eq (by ring)

theorem named_marker (B : Fin 4)
    (big : primeP ≤ A) (parent : primeP ≤ p) (baseCost : CRT.scalarBound primeP ≤ A)
    (pos : 0 < δ) (top : δ ≤ 1) (bp : 0 < b)
    (many : reps δ b ≤ P p) (few : count δ b ≤ P A) (len : length δ b ≤ A)
    (tol : (driftRate δ (needed δ b))⁻¹ ≤ (A:ℝ))
    (hc : c ≠ 0) (ho : c ≠ 1) (cm : RatFunc.C c ∈ opSet omegaK u)
    (hm : small omegaK u m) (hg : UnitVector T g)
    (dg : Near T g (fun r => m*base c r*m⁻¹) (sites p) (width p) (E p+1) (rate δ b))
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 1 K A + 3*u + 19 ≤ d) :
    mass T.wt (fun i => tricolor (T.colors i (m 0)) (T.colors i (m 1))
      (T.colors i (m RatFunc.X)) ∧ T.colors i (m RatFunc.X) = B ∧
      ¬ Mark (T.colors i) m (depth A p u) B ∧ b ≤ atCore T g i) ≤ 5*δ := by
  have room : H 1 K A + 3 + 3*u + 16 ≤ d := by omega
  have ok : 0 < needed δ b := (params pos top bp).1.prior
  have cov := horizontal_sides K big baseCost pos top ok tol
    (frame_tests hm room test) (frame_size hm room ex) le_rfl
  have dr : Near (frame T m) (pull T m g) (base c) (sites p) (width p) (E p+1) (rate δ b) :=
    fun r hr => (pull_move m g (base c r)).trans_le (dg r hr)
  have h := normalized B big parent pos top bp many few len hc ho cm (pull_unit m hg) dr cov
  rw [← frame_mass T m] at h
  refine le_trans (mass_mono T.wt_nn ?_) h
  rintro i ⟨tri,color,no,high⟩
  simp only [baseEvent,missing,Mark,frame_colors,Equiv.Perm.one_apply,pull_at]
  exact ⟨tri,⟨color,no⟩,high⟩

theorem marker
    (big : primeP ≤ A) (parent : primeP ≤ p) (baseCost : CRT.scalarBound primeP ≤ A)
    (pos : 0 < δ) (top : δ ≤ 1) (bp : 0 < b)
    (many : reps δ b ≤ P p) (few : count δ b ≤ P A) (len : length δ b ≤ A)
    (tol : (driftRate δ (needed δ b))⁻¹ ≤ (A:ℝ))
    (hc : c ≠ 0) (ho : c ≠ 1) (cm : RatFunc.C c ∈ opSet omegaK u)
    (hm : small omegaK u m) (hg : UnitVector T g)
    (dg : Near T g (fun r => m*base c r*m⁻¹) (sites p) (width p) (E p+1) (rate δ b))
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 1 K A + 3*u + 19 ≤ d) :
    mass T.wt (fun i => tricolor (T.colors i (m 0)) (T.colors i (m 1))
      (T.colors i (m RatFunc.X)) ∧ ¬ repeatX (T.colors i ∘ m) (depth A p u) ∧
      b ≤ atCore T g i) ≤ 20*δ := by
  let F (B : Fin 4) (i : T.Active) :=
    tricolor (T.colors i (m 0)) (T.colors i (m 1)) (T.colors i (m RatFunc.X)) ∧
    T.colors i (m RatFunc.X) = B ∧ ¬ Mark (T.colors i) m (depth A p u) B ∧
    b ≤ atCore T g i
  have each (B) : mass T.wt (F B) ≤ 5*δ :=
    named_marker B big parent baseCost pos top bp many few len tol hc ho cm hm hg dg test ex lim
  have upper := (mass_exists_le T.wt T.wt_nn F).trans
    (Finset.sum_le_sum (fun B _ => each B))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at upper
  refine le_trans (mass_mono T.wt_nn ?_) (upper.trans_eq (by norm_num; ring))
  rintro i ⟨tri,no,high⟩
  exact ⟨_,tri,rfl,no,high⟩

#print axioms normalized
#print axioms named_marker
#print axioms marker
end ConcreteF.ChildSide
