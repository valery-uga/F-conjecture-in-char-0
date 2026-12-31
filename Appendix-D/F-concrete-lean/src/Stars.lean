import StarsTransport

/-!
# Abundant active points in a paired transversal star

Note H §2, in any common affine frame. We use at most 2 N²+1
different labels for the original probes and at most 2N+1 labels for
the enlarged samples. A common bucket assignment for both spokes
gives 8 M² / N, which implies the stated 8 M³ / N. The conclusion for
a subevent and a bounded witness applies to any finite set of rows
in the prescribed expansion of the core.
-/

open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.Stars
noncomputable section
namespace ConcreteF.Table

variable {k : Type*} [Field k] (T : Table k) {w : k} {d a b N M : ℕ}
  {x y z o r : RatFunc k} {U : Finset (Posn k)}

/-- Embedding a supported slice after an arbitrary small left multiplication. -/
def starsInject {g : Posn k} {l : ℕ}
    (hU : U ⊆ T.expand w a) (hg : small w l g) (le : l+a+4 ≤ d) :
    T.Rows U ↪ T.Rows (T.expand w d) where
  toFun q := (⟨g*q.1.val,by
    obtain ⟨u,hu,t,ht,eq⟩ := Finset.mem_image₂.mp (hU q.1.property)
    refine Finset.mem_image₂.mpr
      ⟨g*u, mem_pool.mpr ((hg.mul (mem_pool.mp hu)).mono le), t,ht,?_⟩
    rw [mul_assoc,eq]⟩,q.2)
  inj' i j e := by
    obtain ⟨h1,h2⟩ := Prod.mk.inj e
    exact Prod.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val h1))) h2

theorem starsInject_read {g : Posn k} {l : ℕ}
    (hU : U ⊆ T.expand w a) (hg : small w l g) (le : l+a+4 ≤ d) (q : T.Rows U)
    (s : RatFunc k) :
    T.χ (T.expand w d) (T.starsInject hU hg le q) s = T.χ U q (g⁻¹ s) :=
  T.read_act g (q.1.val,q.2) s

theorem stars_sample (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hx : x ∈ opSet w b) (hy : y ∈ opSet w b) (hz : z ∈ opSet w b)
    (hr : r ≠ 0) (xf : x ∈ sectionPlane o r) (yf : y ∈ sectionPlane o r)
    (zf : z ∈ sectionPlane o r) (hd : b+N+3 ≤ d) (p : Paint) (s : Finset (Fin N)) :
    mass (T.W (T.expand w d)) (fun q =>
      lone x (sample x y z s) (p.val ∘ T.χ (T.expand w d) q)) ≤ 2 := by
  have hs := (sample_depth hx hy hz s).trans (opSet_mono w hd)
  refine le_trans (T.expanded_le _ (fun c => lone x (sample x y z s) (p.val ∘ c))
    (show (0:ℝ) ≤ 1 by norm_num) size ?_) (by norm_num)
  intro g hg
  exact sample_bound (test g hg) T.nn p hr xf yf zf s hs

variable [CharZero k]

theorem stars_sparse (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hU : U ⊆ T.expand w a)
    (hx : x ∈ opSet w b) (hy : y ∈ opSet w b) (hz : z ∈ opSet w b)
    (hr : r ≠ 0) (xf : x ∈ sectionPlane o r) (yf : y ∈ sectionPlane o r)
    (zf : z ∈ sectionPlane o r) (hM : 0 < M) (hN : 0 < N)
    (hd : b+N+a+6 ≤ d) (p : Paint) :
    mass (T.W U) (fun q => sparse x y z M N (p.val ∘ T.χ U q)) ≤
      8*(M:ℝ)^2 / N := by
  have le : b+N+2+a+4 ≤ d := by omega
  let L := fun i : Fin N => T.starsInject hU (dilate_depth hx i) le
  apply sparse_transport (T.W U) (T.W_nn U) (T.W (T.expand w d)) (T.W_nn _)
    (fun q => p.val ∘ T.χ U q) (fun q => p.val ∘ T.χ (T.expand w d) q)
    L (fun _ _ => rfl) _ hM hN
  · exact T.stars_sample test size hx hy hz hr xf yf zf (by omega) p
  intro i q
  exact funext fun s => congrArg p.val (T.starsInject_read hU (dilate_depth hx i) le q s)

theorem stars_weight (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hU : U ⊆ T.expand w a)
    (hx : x ∈ opSet w b) (hy : y ∈ opSet w b) (hz : z ∈ opSet w b)
    (hr : r ≠ 0) (xf : x ∈ sectionPlane o r) (yf : y ∈ sectionPlane o r)
    (zf : z ∈ sectionPlane o r) (hM : 0 < M) (hN : 0 < N)
    (hd : b+N+a+6 ≤ d) (p : Paint)
    (Q : T.Rows U → Prop)
    (sub : ∀ i, Q i → sparse x y z M N (p.val ∘ T.χ U i))
    (f : T.Rows U → ℝ) (bound : ∀ i, Q i → f i ^ 2 ≤ 1) :
    wgt (T.W U) (fun i => flag (Q i) * f i ^ 2) ≤ 8*(M:ℝ)^2 / N := by
  refine le_trans ?_ (T.stars_sparse test size hU hx hy hz hr xf yf zf hM hN hd p)
  apply wgt_mono (T.W_nn _)
  intro q
  by_cases h : Q q
  · rw [flag_true h,one_mul,flag_true (sub q h)]
    exact bound q h
  rw [flag_false h,zero_mul]
  exact flag_nn _

/-- The coefficient of Note H §2, for the original support and the
weight associated to a bounded witness. -/
theorem stars_noteH (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hU : U ⊆ T.expand w a)
    (hx : x ∈ opSet w b) (hy : y ∈ opSet w b) (hz : z ∈ opSet w b)
    (hr : r ≠ 0) (xf : x ∈ sectionPlane o r) (yf : y ∈ sectionPlane o r)
    (zf : z ∈ sectionPlane o r) (hM : 0 < M) (hN : 0 < N)
    (hd : b+N+a+6 ≤ d) (p : Paint)
    (Q : T.Rows U → Prop)
    (sub : ∀ i, Q i → sparse x y z M N (p.val ∘ T.χ U i))
    (f : T.Rows U → ℝ) (bound : ∀ i, Q i → f i ^ 2 ≤ 1) :
    wgt (T.W U) (fun i => flag (Q i) * f i ^ 2) ≤ 8*(M:ℝ)^3 / N := by
  refine (T.stars_weight test size hU hx hy hz hr xf yf zf hM hN hd p Q sub f bound).trans ?_
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide : 2 ≤ 3)) (by norm_num))
    (Nat.cast_nonneg _)

/-- If N is chosen as in the note, at least 99α/100 of the initial
mass remains on rows with more than M active labels. -/
theorem stars_abundant (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hU : U ⊆ T.expand w a)
    (hx : x ∈ opSet w b) (hy : y ∈ opSet w b) (hz : z ∈ opSet w b)
    (hr : r ≠ 0) (xf : x ∈ sectionPlane o r) (yf : y ∈ sectionPlane o r)
    (zf : z ∈ sectionPlane o r) (hM : 0 < M) (hN : 0 < N)
    (hd : b+N+a+6 ≤ d) (p : Paint)
    (P : T.Rows U → Prop) (f : T.Rows U → ℝ)
    (named : ∀ i, P i → p.val (T.χ U i x) = 1 ∧ p.val (T.χ U i y) = 2 ∧ p.val (T.χ U i z) = 3)
    (bound : ∀ i, P i → f i ^ 2 ≤ 1) {α : ℝ} (ha : 0 < α)
    (cap : 1000*(M:ℝ)^3 ≤ (N:ℝ)*α)
    (lower : α ≤ wgt (T.W U) (fun i => flag (P i) * f i ^ 2)) :
    99*α/100 ≤ wgt (T.W U) (fun i => flag (P i ∧ M <
      ((marks x y z N).filter fun u => (p.val ∘ T.χ U i) u ≠ 0).card) * f i ^ 2) := by
  let count := fun i : T.Rows U =>
    ((marks x y z N).filter fun u => (p.val ∘ T.χ U i) u ≠ 0).card
  let Q := fun i => P i ∧ count i ≤ M
  have est := T.stars_noteH test size hU hx hy hz hr xf yf zf hM hN hd p Q
    (fun i e => ⟨(named i e.1).1,(named i e.1).2.1,(named i e.1).2.2,e.2⟩)
    f (fun i e => bound i e.1)
  have small : 8*(M:ℝ)^3 / N ≤ 8*α/1000 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
    linarith
  have split :
      wgt (T.W U) (fun i => flag (P i) * f i ^ 2) =
        wgt (T.W U) (fun i => flag (Q i) * f i ^ 2) +
        wgt (T.W U) (fun i => flag (P i ∧ M < count i) * f i ^ 2) := by
    rw [← wgt_add]
    apply congrArg (wgt (T.W U))
    funext i
    rcases lt_or_ge M (count i) with hc | hc
    · simp [Q,hc,not_le.mpr hc]
    · simp [Q,hc,not_lt.mpr hc]
  rw [split] at lower
  change 99*α/100 ≤ wgt (T.W U) (fun i => flag (P i ∧ M < count i) * f i ^ 2)
  linarith only [lower,est,small,ha]

#print axioms stars_sparse
#print axioms stars_weight
#print axioms stars_noteH
#print axioms stars_abundant
end ConcreteF.Table
