import PencilPrepared
import AdaptiveChart

/-!
# An unconditional place offer on the regular horizontal event

Combine the pencil of side witnesses with the signed selection on
the horizontal triangle. The two base-dilation witnesses and the
additive witness have all been constructed. Only numerical prices
and finite table conditions appear in the input.

Both kinds of places are possible at this point. For each side, the
width denominator is given before the continuation controls the depth
of its final tests.
-/
open scoped Classical
open ExplicitCurve
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (moveConst targets atCore)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {u A x d : ℕ} {α η τ ε : ℝ} {K : Size} {T : Table Ground}

def tests (K : Size) (s w : ℕ) (i : Fin 2) :=
  targets moveConst (Tree.pairAction Ground i) (sites s) (cutWindow s) (K w) w

structure Offer (T : Table Ground) (K : Size) (u d : ℕ) (α τ η : ℝ) where
  s : ℕ
  big : primeP ≤ s
  old : u ≤ s
  w : Fin 2 → ℕ
  earlier : ∀ i, E s ≤ w i
  cost : ∀ i, K (w i) ≤ d
  y : Fin 2 → ↥(sites s) → T.Point → ℝ
  family : ∀ i, Positive.Family T (y i) (tests K s (w i) i) η
  value : ∀ i v p, y i v p ≤ 1
  cover : mass T.wt (fun j => childAt T u j ∧
    ¬∃ i v, Signed.level τ α ≤ atCore T (y i v) j) ≤ 4*α

theorem cover_base (T : Table Ground) (u : ℕ) (i : T.Active) (w : childAt T u i) :
    baseEvent T i := by
  have tr : ∀ a b c : Fin 4, ({a,b,c} : Finset (Fin 4)) = {1,2,3} →
      TriEnergy.tricolor a b c := by decide +kernel
  exact tr _ _ _ (SecondChart.seen_three.mp w.1)

structure Ready (u x A : ℕ) (α τ η ε : ℝ) : Prop where
  early : primeP ≤ x
  old : u+2 ≤ x
  before : x ≤ A
  loss : (x:ℝ)⁻¹ ≤ α
  top : α ≤ 1
  level : (x:ℝ)⁻¹ ≤ τ
  base : τ ≤ (α^3/2^16)/4
  pencil : τ ≤ Pencil.threshold u α
  drift : (x:ℝ)⁻¹ ≤ η
  motion : ε ≤ 2*Signed.workError τ α (starRate x) η
  paid : Pencil.Paid u A α ε

theorem introduce (q : Ready u x A α τ η ε) (core : Core T) (K : Size)
    (room : H 6 K A ≤ actionDepth) :
    Nonempty (Offer T K u (H 6 K A) α τ η) := by
  obtain ⟨c,ac,bound,g,good,joint,loss⟩ :=
    Pencil.prepared K q.paid core.tests core.expand room
  have xc := q.before.trans ac
  have ze := xc.trans (E.grows _)
  have fin := bound.trans room
  obtain ⟨a⟩ := regular_frame_at K (q.early.trans ze)
    ((WordEst.inv_mono ((by decide : 100 ≤ 256).trans (Price.large q.early)) ze).trans q.loss)
    q.top core.tests core.boundary core.size fin
  have dg := Pencil.Chart.transfer q.paid ac joint a q.motion
  have pos := (WordEst.inv_pos_of ((by decide : 100 ≤ 256).trans (Price.large q.early))).trans_le q.loss
  have up : τ ≤ 1 := q.base.trans (by linarith only [pow_le_one₀ pos.le q.top (n:=3)])
  let F := fun i => Cert (plane u) (T.colors i)
  have loc := flexible a q.early ze q.level up q.loss q.top q.drift
    ((plane_depth u).trans (opSet_mono _ q.old)) (plane_linear u) core.tests core.size fin
    (F := F) (fun _ h => h) good.finite good.nn good.norm dg
  choose w start finish y families values using loc
  have sc := (frame_le (E c)).trans ((E.grows _).trans a.large)
  have x0 := ze.trans sc
  have endAt : H 0 K a.b ≤ H 6 K A := by
    have f := end_le_chart a (le_refl _) (q.early.trans ze)
    exact f.trans bound
  refine ⟨⟨a.x,q.early.trans x0,(Nat.le_add_right _ 2).trans (q.old.trans x0),w,
    fun i => a.window.trans (start i),fun i => (finish i).trans endAt,
    y,fun i => Positive.family_of_signed T (families i),values,?_⟩⟩
  let miss := fun (i : Fin 2) j => F j ∧ τ ≤ atCore T (a.f i) j ∧ τ ≤ atCore T g j ∧
    ¬∃ v, Signed.level τ α ≤ atCore T (y i v) j
  have mb (i : Fin 2) : mass T.wt (miss i) ≤ α := (families i).cover.le
  have b := mass_or T.wt_nn (mass_or T.wt_nn loss a.cover.le)
    (mass_or T.wt_nn (mb 0) (mb 1))
  refine le_trans (mass_mono T.wt_nn ?_) (b.trans_eq (by ring))
  rintro j ⟨h,none⟩
  rcases lt_or_ge (atCore T g j) (Pencil.threshold u α) with low|high
  · exact .inl (.inl ⟨h.2,low⟩)
  by_cases gap : ∀ i, atCore T (a.f i) j < (α^3/2^16)/4
  · exact .inl (.inr ⟨cover_base T u j h,gap⟩)
  obtain ⟨i,hi⟩ := not_forall.mp gap
  have failed : miss i j := ⟨h.2,q.base.trans (not_lt.mp hi),q.pencil.trans high,
    fun ⟨v,hv⟩ => none ⟨i,v,hv⟩⟩
  fin_cases i
  · exact .inr (.inl failed)
  exact .inr (.inr failed)

#print axioms cover_base
#print axioms introduce
end ConcreteF.Windows.Regular
