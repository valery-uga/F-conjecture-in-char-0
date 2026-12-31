import VecClipDisjointDefs

/-!
# Contraction and disjoint-place comparison

The group equalities here are the ones actually used by Note I §4.
They allow the scalar actions, the places and their windows to be
specified separately. The output loss has no dependence on the number
of places, their widths or the lengths of the lists.
-/
open scoped Classical
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k] (T : Table k)
    {A : Type*} [Fintype A] {q : A → ℝ}
    {f : T.Point → ℝ} {x y z : Posn k}

theorem shift_product_drift (hf : FiniteVec T f) (x y : Posn k) :
    rootNorm T (shift T (x*y) f-f) ≤ rootNorm T (shift T x f-f) +
      rootNorm T (shift T y f-f) := by
  rw [shift_mul]
  refine (rootNorm_triangle T ((hf.shift y).shift x) (hf.shift x) hf).trans_eq ?_
  rw [rootNorm_shift_sub,add_comm]

/-- The scalar contraction estimate (4), also valid for inverse scaling. -/
theorem shift_contraction (hf : FiniteVec T f) (rel : x*y = z*x) :
    rootNorm T (shift T y f-f) ≤ 2*rootNorm T (shift T x f-f) +
      rootNorm T (shift T z f-f) := by
  have eq : y = x⁻¹*(z*x) := by rw [← rel, inv_mul_cancel_left]
  calc
    _ = rootNorm T (shift T (x⁻¹*(z*x)) f-f) := by rw [← eq]
    _ ≤ _ := by
      apply (shift_product_drift T hf _ _).trans
      rw [rootNorm_inv_sub]
      linarith only [shift_product_drift T hf z x]

theorem avgShift_commutes (q : A → ℝ) (s : A → Posn k) (f : T.Point → ℝ)
    (h : ∀ a, Commute y (s a)) :
    shift T y (avgShift T q s f) = avgShift T q s (shift T y f) := by
  rw [avgShift,avgShift,shift_mix]
  refine congrArg (mix T q) (funext fun a => ?_)
  rw [← shift_mul,← shift_mul,(h a).eq]

theorem avgShift_commute_drift (hq : IsLaw q) (s : A → Posn k)
    (hf : FiniteVec T f) (h : ∀ a, Commute y (s a)) :
    rootNorm T (shift T y (avgShift T q s f) - avgShift T q s f) ≤
    rootNorm T (shift T y f - f) := by
  rw [avgShift_commutes T q s _ h,← avgShift_sub]
  exact rootNorm_mix_shift_le T hq s ((hf.shift y).sub hf)

theorem split_drift (hq : IsLaw q) (s : A → Posn k) (hf : FiniteVec T f)
    (comm : ∀ a, Commute y (s a)) {u : ℝ}
    (dx : rootNorm T (shift T x (avgShift T q s f) - avgShift T q s f) ≤ u)
    (dy : rootNorm T (shift T y f - f) ≤ u) :
    rootNorm T (shift T (x*y) (avgShift T q s f) - avgShift T q s f) ≤ 2*u :=
  (shift_product_drift T (finiteVec_avgShift T q s hf) _ _).trans
    ((add_le_add dx ((avgShift_commute_drift T hq s hf comm).trans dy)).trans_eq (two_mul _).symm)

variable {E : T.Active → Prop} {C I J : Finset (Posn k)}
    {τ δ u η L : ℝ}

theorem exclusion_high (ex : TranslationExclusion T E C (δ * τ^2) η)
    (hf : FiniteVec T f) (nf : 0 ≤ f) (bf : rootNorm T f ≤ 1)
    (ht : 0 < τ) (ht1 : τ ≤ 1)
    (drift : ∀ c ∈ C, rootNorm T (shift T c f-f) ≤ η) :
    mass T.wt (fun i => E i ∧ τ ≤ f (row T T.core i)) < δ := by
  let h := fun i => min (f i) 1
  have nh : 0 ≤ h := fun i => le_min (nf i) zero_le_one
  have bh : rootNorm T h ≤ 1 := by
    apply le_trans _ bf
    apply rootNorm_mono T hf.min_one hf
    intro i
    rw [abs_of_nonneg (show 0 ≤ h i from nh i),abs_of_nonneg (show 0 ≤ f i from nf i)]
    exact min_le_left _ _
  have dh (c : Posn k) (hc : c ∈ C) : rootNorm T (shift T c h-h) ≤ η :=
    (rootNorm_min_one_sub_le T (hf.shift c) hf).trans (drift c hc)
  have bound := ex h hf.min_one nh (fun _ => min_le_right _ _) bh dh
  exact (mass_mono T.wt_nn (fun _ hi => ⟨hi.1,le_min hi.2 ht1⟩)).trans_lt
    (high_on_event_lt T E h ht bound)

theorem disjoint_places (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ)
    (hL : 1 ≤ L) (hu : 0 ≤ u) (dr : 2*u ≤ η)
    (many : 16 ≤ L*δ*τ^2) (small : 64*(1+L)*u ≤ δ*τ^2)
    (ex : TranslationExclusion T E C ((δ/4)*(τ/(2*L))^2) η)
    (split : SplitAverage T C I J u) : DisjointTest T E I J τ δ u := by
  intro f g hf hg nf ng bf bg df dg
  obtain ⟨A,q,sub,hq,self,test⟩ := split g hg ng bg
  let s : ↥A → Posn k := Subtype.val
  let b := avgShift T q s g
  have hb : FiniteVec T b := finiteVec_avgShift T q s hg
  have nb : 0 ≤ b := avgShift_nn T hq s ng
  have bb : rootNorm T b ≤ 1 := (rootNorm_mix_shift_le T hq s hg).trans bg
  have db (c : Posn k) (hc : c ∈ C) : rootNorm T (shift T c b-b) ≤ η := by
    obtain ⟨x,y,rfl,hj,comm,dx⟩ := test c hc
    exact (split_drift T hq s hg (fun a => comm _ a.property) dx (dg y hj)).trans dr
  have p : 0 < 2*L := by linarith
  have bt : τ/(2*L) ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
  have high := exclusion_high T ex hb nb bb (div_pos ht p) bt db
  have low := clip_bound T hq s hg hf ng nf bg bf ht hL hu
    (fun a => df _ (sub a.property)) (fun a => self _ a.property)
  let miss := clipEvent T g f b τ L
  let hit := fun i => E i ∧ τ/(2*L) ≤ b (row T T.core i)
  have inc (i : T.Active) (hi : E i ∧ τ ≤ f (row T T.core i) ∧ τ ≤ g (row T T.core i)) :
      miss i ∨ hit i := by
    rcases lt_or_ge (b (row T T.core i)) (τ/(2*L)) with t|t
    · exact Or.inl ⟨hi.2.2,hi.2.1,t⟩
    · exact Or.inr ⟨hi.1,t⟩
  exact (mass_mono T.wt_nn inc).trans ((mass_union_le T.wt_nn miss hit).trans
    ((add_le_add low high.le).trans (clip_separation_budget ht hL hd many small).le))

/-- The exact parameter choices of Note I §4. -/
def separationL (τ δ : ℝ) : ℝ := ⌈16/(δ*τ^2)⌉₊
def separationLevel (τ δ : ℝ) : ℝ := τ/(2*separationL τ δ)
def separationError (τ δ η : ℝ) : ℝ :=
  min (η/4) (δ*τ^2/(64*(1+separationL τ δ)))

theorem separationL_bounds (ht : 0 < τ) (ht1 : τ ≤ 1)
    (hd : 0 < δ) (hd1 : δ ≤ 1) :
    1 ≤ separationL τ δ ∧ 16 ≤ separationL τ δ*δ*τ^2 := by
  have h := (div_le_iff₀ (show 0 < δ*τ^2 by positivity)).mp
    (Nat.le_ceil (16/(δ*τ^2)))
  have le : δ * τ^2 ≤ 1 := mul_le_one₀ hd1 (sq_nonneg _) (pow_le_one₀ ht.le ht1)
  have m : 16 ≤ separationL τ δ * δ * τ^2 := by
    rw [mul_assoc,separationL]
    exact h
  have n : 0 ≤ separationL τ δ := Nat.cast_nonneg _
  exact ⟨by linarith only [m,mul_le_of_le_one_right n le],m⟩

theorem disjoint_windows (ht : 0 < τ) (ht1 : τ ≤ 1)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η)
    (ex : TranslationExclusion T E C ((δ/4)*(separationLevel τ δ)^2) η)
    (split : SplitAverage T C I J (separationError τ δ η)) :
    DisjointTest T E I J τ δ (separationError τ δ η) := by
  obtain ⟨hL,m⟩ := separationL_bounds ht ht1 hd hd1
  have p : 0 < 64*(1+separationL τ δ) := by linarith
  have hu : 0 ≤ separationError τ δ η := le_min (by positivity) (div_nonneg (by positivity) p.le)
  apply disjoint_places T ht ht1 hd hL hu _ m _ ex split
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by linarith)
  · rw [mul_comm]
    exact (le_div_iff₀ p).mp (min_le_right _ _)

#print axioms shift_contraction
#print axioms split_drift
#print axioms exclusion_high
#print axioms disjoint_places
#print axioms disjoint_windows
end ConcreteF.TriEnergy
