import StarsProfileCompare
import LocalEightArrayLines

/-!
# The restricted line rule for every transversal sample

The bound on the arithmetic depth covers all offsets in the line
experiment, including the two residual sums used to evaluate a pair.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.LabelHeight RationalSections.Compactness
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Row

variable {k H : Type*} [Field k]
variable (T : Table k) (U : Finset (Posn k)) (o v h : RatFunc k) (r : H → k) (p : Paint)
    {w : k} {s m d : ℕ} {f : T.Point → ℝ} {e : ℝ}

theorem positive_reading (test : T.tests w d) (hU : U ⊆ T.expand w d)
    (b : T.Rows U) (hb : 0 < density T U f b) :
    LinesOn (opSet w d) (p.val ∘ T.χ U b) ∧ QuartetsOn (opSet w d) (p.val ∘ T.χ U b) := by
  have hw : 0 < T.W U b := pos_of_mul_pos_left hb (sq_nonneg _)
  have wt : 0 < T.weights b.2 := by
    by_contra! le
    exact hw.not_ge (div_nonpos_of_nonpos_of_nonneg le (Nat.cast_nonneg _))
  have law := Stars.paint_law (test _ (hU b.1.property)) p
  exact ⟨law.lines T.nn b.2 wt,law.quartets T.nn b.2 wt⟩

theorem onRuns {X : H → RatFunc k} {S : Finset (RatFunc k)} {c : RatFunc k → Fin 4}
    (law : LinesOn S c) (small : ∀ i, X i ∈ S)
    (aff : ∃ b l, ∀ i, runs b l (X i)) : ¬allActive (c ∘ X) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩
  obtain ⟨b,l,eq⟩ := aff
  obtain ⟨a,ha⟩ := eq i
  obtain ⟨c',hc⟩ := eq j
  obtain ⟨d,hd⟩ := eq k
  apply law b l a c' d
  · rw [←ha]; exact small i
  · rw [←hc]; exact small j
  · rw [←hd]; exact small k
  · rw [←ha]; exact hi
  · rw [←hc]; exact hj
  · rw [←hd]; exact hk

variable [Fintype H]

theorem onLines_actual (test : T.tests w d) (hU : U ⊆ T.expand w d)
    (hm : 100 ≤ m) (hn : Fintype.card H ≤ m)
    (hr : ∀ i, RatFunc.C (r i) ∈ opSet w m)
    (ho : o ∈ opSet w m) (hv : v ∈ opSet w m) (hh : h ∈ opSet w m)
    (room : P m + 3 ≤ d) (f : T.Point → ℝ) :
    onLines r (Subtype.val : ↥(scalars w m) → k)
      (color T U o v h r p) (density T U f) := by
  intro u b hb
  refine onRuns (X := fun i => basePoint o v h (r i) (line r Subtype.val i u))
    (positive_reading T U p test hU b hb).1 ?_ (line_affine_runs _ _ _ _ _ _)
  intro i
  refine opSet_mono w room
    (basePoint_mem (opSet_mono _ (P.grows _) ho) (opSet_mono _ (P.grows _) hv)
      (opSet_mono _ (P.grows _) hh) (opSet_mono _ (P.grows _) (hr i)) ?_)
  exact rest_small hm hn hr (fun a => scalar_iff.mp a.property) i Finset.univ u

theorem Stable.rests (hs : ∀ i, i.1 ∉ U → f i = 0) (hf : rootNorm T f ≤ 1)
    (he : 0 < e) (hm : 100 ≤ m) (hn : Fintype.card H ≤ m)
    (hr : ∀ i, RatFunc.C (r i) ∈ opSet w m)
    {q : ↥(scalars w m) → ℝ}
    (st : Stable T U (color T U o v h r p) (density T U f) Subtype.val q
      (scalars w (P m)) e) :
    GoodRests r Subtype.val (color T U o v h r p) q (density T U f) (5*e) := by
  intro i j _ c u
  apply subprob_L1 _ (density_nn _ _ _) (density_sub T U hs hf) _ (by positivity)
  exact st _ _ _ (scalar_iff.mpr (rest_small hm hn hr
    (x := (Subtype.val : ↥(scalars w m) → k)) (fun a => scalar_iff.mp a.property) i _ u))

theorem Stable.comparison (hs : ∀ i, i.1 ∉ U → f i = 0) (hf : rootNorm T f ≤ 1)
    (he : 0 < e) {a : ℝ} (ha : 0 < a) (hm : P m ≤ E s)
    {q : ↥(scalars w m) → ℝ} (hq : IsLaw q)
    (st : Stable T U (color T U o v h r p) (density T U f) Subtype.val q
      (scalars w (P m)) e) (drift : Drift T h f w (E s) e) :
    Comparison (density T U f) (color T U o v h r p)
      (profile Subtype.val (color T U o v h r p) q) (scalars w m)
      a (cmpLoss (Fintype.card H) a e) := by
  apply profile_comparison T U o v h r p Subtype.val q hs hf hq he ha st
  · intro t ht a
    rw [scalar_iff,map_sub]
    exact opSet_mono w (depth_room m) (opSet_sub (scalar_iff.mp a.property) (scalar_iff.mp ht))
  exact fun z hz => drift _ (opSet_mono w hm (scalar_iff.mp hz))

#print axioms onLines_actual
#print axioms Stable.rests
#print axioms Stable.comparison
end ConcreteF.Row
