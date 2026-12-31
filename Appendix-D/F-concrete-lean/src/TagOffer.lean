import TagChart

/-! The two side families can use one common width. -/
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

theorem uniform_offer (q : Ready u x A α τ η ε) (core : Core T) (K : Size)
    (room : H 6 K A ≤ actionDepth) :
    ∃ o : Offer T K u (H 6 K A) α τ η, x ≤ o.s ∧ ∀ i, o.w i = o.w 0 := by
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
  have loc := dual_flexible a q.early ze q.level up q.loss q.top q.drift
    ((plane_depth u).trans (opSet_mono _ q.old)) (plane_linear u) core.tests core.size fin
    (F := F) (fun _ h => h) good.finite good.nn good.norm dg
  obtain ⟨w,start,finish,outputs⟩ := loc
  choose y families values using outputs
  have sc := (frame_le (E c)).trans ((E.grows _).trans a.large)
  have x0 := ze.trans sc
  have endAt : H 0 K a.b ≤ H 6 K A := by
    have f := end_le_chart a (le_refl _) (q.early.trans ze)
    exact f.trans bound
  refine ⟨⟨a.x,q.early.trans x0,(Nat.le_add_right _ 2).trans (q.old.trans x0),fun _ => w,
    fun _ => a.window.trans start,fun _ => finish.trans endAt,
    y,fun i => Positive.family_of_signed T (families i),values,?_⟩,x0,fun _ => rfl⟩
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

variable {b t : ℕ}
theorem paired_ordered (j : ℕ) (core : Core T) (big : primeP ≤ u) (lo : u ≤ b) (le : b ≤ t)
    (la : (b:ℝ)⁻¹ ≤ α) (ha : α ≤ 1) (he : (t:ℝ)⁻¹ ≤ η)
    (room : jump (j+8) t ≤ actionDepth) :
    ∃ o : Offer T (jump j) u (jump (j+8) t) α (mark b) η, t ≤ o.s ∧ ∀ i, o.w i = o.w 0 := by
  have p := below ((big.trans lo).trans le) j
  obtain ⟨a,early,same⟩ := uniform_offer (order_ready big lo le la ha he) core (jump j) (p.trans room)
  exact ⟨a.raise p,(E.grows _).trans early,same⟩


end ConcreteF.Windows.Regular

namespace ConcreteF.Windows.Initial
variable {T : Table Ground} {x : ℕ}

theorem long_offer (core : Core T) (h : Outer x) :
    ∃ o : Offer T x, jump 10000 x ≤ o.s ∧ ∀ i, o.w i = o.w 0 :=
  Regular.paired_ordered 620000 core h.large le_rfl ((jump 10000).grows x)
    (loss_small h) (by norm_num [loss]) le_rfl (long h)

theorem common_offer (core : Core T) (h : Outer x) :
    ∃ o : Offer T x, ∀ i, o.w i = o.w 0 := by
  obtain ⟨o,_,same⟩ := long_offer core h
  exact ⟨o,same⟩

#print axioms long_offer
end ConcreteF.Windows.Initial
