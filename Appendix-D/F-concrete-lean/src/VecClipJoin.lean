import VecClipMatching
import VecClipSelected

/-!
# Joining two positive families

The existing place indices are kept throughout. The resulting family
moves little under both lists, one for translations and the other for
normalizers. Losses are summed over the original indices, so the conclusion
does not require the initial overlap events to be disjoint.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Matching
open ConcreteF.TriEnergy.Positive (Family)

variable {k I : Type*} [Field k] [Fintype I] (T : Table k)
    {f g : I → T.Point → ℝ} {X₀ Y₀ : I → Finset (Posn k)}
    {e u v τ L δ : ℝ}

/-- The translated and normalized outputs use the same family of vectors. -/
structure Joined (f g b : I → T.Point → ℝ) (X Y : I → Finset (Posn k))
    (τ L e r : ℝ) : Prop where
  trans : Family T b X (2*e)
  normals : Family T b Y (5*e)
  covered : (∑ i, mass T.wt (clipEvent T (f i) (g i) (b i) τ L)) ≤ r

set_option maxHeartbeats 800000 in
theorem join_layers (S X Y : ℕ → I → Finset (Posn k)) {N : ℕ}
    (he : 0 < e) (he1 : e ≤ 1) (hn : 4 ≤ (N:ℝ)*e^2)
    (one : ∀ j ≤ N, ∀ i, 1 ∈ S j i)
    (inside : ∀ j < N, ∀ i, S (j+1) i ⊆ S j i)
    (tr : ∀ j < N, ∀ i, ∀ a ∈ S (j+1) i, ∀ x ∈ X j i, x*a ∈ S j i)
    (nm : ∀ j < N, ∀ i, ∀ a ∈ S (j+1) i, ∀ y ∈ Y j i, y*a*y⁻¹ ∈ S j i)
    (tests : ∀ j < N, ∀ i, S (j+1) i ⊆ X j i)
    (support : ∀ j < N, ∀ i, S (j+1) i ⊆ X₀ i)
    (stabilizers : ∀ j < N, ∀ i, Y j i ⊆ Y₀ i)
    (hf : Family T f Y₀ u) (hg : Family T g X₀ v)
    (hu : 0 ≤ u) (us : u ≤ e^2) (hv : 0 ≤ v) (ht : 0 < τ) (hL : 0 < L) :
    ∃ j < N, ∃ q : ∀ i, ↥(S (j+1) i) → ℝ, (∀ i, IsLaw (q i)) ∧
      Joined T f g (fun i => avgShift T (q i) Subtype.val (f i))
        (X j) (Y j) τ L e (2/τ^2*(L⁻¹+v+L*(2*e))) := by
  let w := fun _ : I => (1:ℝ)
  have hw (i) : 0 ≤ w i := zero_le_one
  have size : familySq T w f ≤ 4 := by
    simpa only [familySq,wgt,w,one_mul] using hf.size.trans (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨a,ha,ma⟩ := hf.motion
  obtain ⟨c,hc,mc⟩ := hg.motion
  have sizes : wgt w (fun i => a i ^2) ≤ (e^2)^2 := by
    simpa only [wgt,w,one_mul] using ha.trans (pow_le_pow_left₀ hu us 2)
  obtain ⟨j,hj,q,law,⟨r,hr,mr⟩,⟨d,hd,md⟩⟩ :=
    separate_average T w hw f hf.finite size S X Y he he1 hn one inside tr nm
      (fun j hj => ⟨a,sizes,fun i y hy => ma i y (stabilizers j hj i hy)⟩)
  simp only [wgt,w,one_mul] at hr hd
  let b := fun i => avgShift T (q i) Subtype.val (f i)
  have fin (i : I) : FiniteVec T (b i) := finiteVec_avgShift T _ _ (hf.finite i)
  have nn (i : I) : 0 ≤ b i := avgShift_nn T (law i) _ (hf.pos i)
  have budget : ∑ i, sqNorm T (b i) ≤ 1 :=
    le_trans (Finset.sum_le_sum fun i _ => Common.sq_avg_le T (law i) _ (hf.finite i)) hf.size
  refine ⟨j,hj,q,law,⟨fin,nn,budget,r,hr,mr⟩,⟨fin,nn,budget,d,hd,md⟩,?_⟩
  exact clip_joint T law (fun _ => Subtype.val) hf.finite hg.finite hf.pos hg.pos
    hf.size hg.size ht hL hv (by positivity)
    (fun i a => mc i _ (support j hj i a.property))
    (fun i a => mr i _ (tests j hj i a.property)) hc hr

theorem joint_loss (ht : 0 < τ) (hL : 1 ≤ L) (many : 64 ≤ L*δ*τ^2)
    (small : 128*(1+L)*e ≤ δ*τ^2) (hv : v ≤ 2*e) :
    2/τ^2*(L⁻¹+v+L*(2*e)) ≤ δ/16 := by
  apply le_trans _ (clip_budget ht hL many small)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hv]

/-- Combine two lists by group multiplication. The allowance is a sum
of the two original drift allowances. -/
theorem factor_family {Z : I → Finset (Posn k)}
    (hx : Family T f X₀ u) (hy : Family T f Y₀ v)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (fac : ∀ i, ∀ z ∈ Z i, ∃ x ∈ X₀ i, ∃ y ∈ Y₀ i, z = x*y) :
    Family T f Z (u+v) := by
  obtain ⟨r,hr,mr⟩ := hx.motion
  obtain ⟨d,hd,md⟩ := hy.motion
  refine ⟨hx.finite,hx.pos,hx.size,fun i => r i + d i,?_,?_⟩
  · have pair := clip_sum_cs hu hv hr hd
    simp only [add_sq,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    linarith only [pair,hr,hd]
  · intro i z hz
    obtain ⟨x,hx',y,hy',rfl⟩ := fac i z hz
    exact (shift_product_drift T (hx.finite i) x y).trans
      (add_le_add (mr _ _ hx') (md _ _ hy'))

/-- For a union of the two lists no identity in either is necessary. -/
theorem union_family (hx : Family T f X₀ u) (hy : Family T f Y₀ v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Family T f (fun i => X₀ i ∪ Y₀ i) (u+v) := by
  obtain ⟨r,hr,mr⟩ := hx.motion
  obtain ⟨d,hd,md⟩ := hy.motion
  refine ⟨hx.finite,hx.pos,hx.size,fun i => |r i| + |d i|,?_,?_⟩
  · have er : ∑ i, |r i|^2 ≤ u^2 := by simpa only [sq_abs] using hr
    have ed : ∑ i, |d i|^2 ≤ v^2 := by simpa only [sq_abs] using hd
    have pair := clip_sum_cs hu hv er ed
    simp only [add_sq,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    linarith only [pair,er,ed]
  · intro i z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact ((mr i z h).trans (le_abs_self _)).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact ((md i z h).trans (le_abs_self _)).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem Joined.union {X Y : I → Finset (Posn k)} {b : I → T.Point → ℝ} {r : ℝ}
    (out : Joined T f g b X Y τ L e r) (he : 0 ≤ e) :
    Family T b (fun i => X i ∪ Y i) (7*e) := by
  simpa only [show 2*e+5*e=7*e by ring] using
    union_family T out.trans out.normals (by positivity) (by positivity)

#print axioms join_layers
#print axioms factor_family
#print axioms Joined.union
end ConcreteF.TriEnergy.Matching
