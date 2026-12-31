import VecTreePick
import VecTreeAdjoint
import VecBasicFamily

/-!
# Movement under the requested multipliers and the child averages

The bounds use one common minimization for all side and test indices.
In particular no error term here grows with the number of multipliers.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k : Type*} [Field k] {G I J N A : Type*} [Group G] [Fintype I] [Fintype A]
    {T : Table k} {D : I → G →* Posn k} {w : I → ℝ} {f : Vectors T I}
    {o : Offer G J} {t : ℝ}

theorem norm_of_sq {v : Vectors T I} {a : ℝ}
    (ha : 0 ≤ a) (h : familySq T w v ≤ a^2) : familyNorm T w v ≤ a :=
  Real.sqrt_le_iff.mpr ⟨ha,h⟩

theorem norm_of_unit {v : Vectors T I} (h : familySq T w v ≤ 1) :
    familyNorm T w v ≤ 1 := norm_of_sq zero_le_one (by simpa using h)

theorem sq_of_norm {v : Vectors T I} {a : ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : familyNorm T w v ≤ a) : familySq T w v ≤ a^2 := by
  rw [← familyNorm_sq T w hw]
  exact pow_le_pow_left₀ (familyNorm_nn T w _) h 2

theorem avg_diff_le {q : A → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, FiniteVec T (f i)) (hq : IsLaw q) (x : A → G)
    (le : ∀ a, familyNorm T w (move T D (x a) f - f) ≤ t) :
    familyNorm T w (average T D q x f - f) ≤ t := by
  rw [average_diff T D hq x]
  refine (familyNorm_mix_le T w hw hq (V := fun a => move T D (x a) f - f)
    (fun a i => (move_finite T D hf _ _).sub (hf i))).trans ?_
  exact hq.le le

theorem back_diff_le {q : A → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, FiniteVec T (f i)) (hq : IsLaw q) (x : A → G)
    (le : ∀ a, familyNorm T w (move T D (x a) f - f) ≤ t) :
    familyNorm T w (backward T D q x f - f) ≤ t := by
  apply avg_diff_le hw hf hq (fun a => (x a)⁻¹)
  intro a
  rw [move_inverse_norm,familyNorm_sub_comm]
  exact le a

namespace Minima
variable (m : Minima T D w f o t) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, FiniteVec T (f i)) (ht : 0 ≤ t) (size : familySq T w f ≤ 1)
include hw

theorem norm_sq : familySq T w m.b ≤ familySq T w f :=
  m.first.min_le hw o.hasOne

include size in
theorem residual_small : familySq T w (f - m.b) ≤ 1 :=
  (m.first.identity o.hasOne).trans ((sub_le_self _ (familySq_nonneg T w hw _)).trans size)

include hf
omit hw in
theorem inner : familySq T w m.b ≤ familyPair T w m.b f := by
  have e : familySq T w (f-m.b) ≤ familySq T w f - familySq T w m.b :=
    m.first.identity o.hasOne
  rw [familySq_sub T w hf (m.b_finite hf),familyPair_comm] at e
  linarith only [e]

include ht

theorem near {v : Vectors T I} (hv : ∀ i, FiniteVec T (v i))
    (h : familySq T w (v-m.z) ≤ t^2) :
    familyNorm T w (v-m.b) ≤ 2*t := by
  refine (familyNorm_triangle T w hw hv (m.z_finite hf) (m.b_finite hf)).trans ?_
  rw [familyNorm_sub_comm T w m.z m.b,two_mul]
  exact add_le_add (norm_of_sq ht h) (norm_of_sq ht m.center_sq)

theorem drift (x : G) (hx : x ∈ o.tests) :
    familyNorm T w (move T D x m.b - m.b) ≤ 2*t :=
  m.near hw hf ht (move_finite T D (m.b_finite hf) _) (m.first_sq x hx)

theorem child_close (j : J) : familyNorm T w (m.childAvg j - m.b) ≤ 2*t :=
  m.near hw hf ht (m.child_finite hf j) (m.other_sq j)

theorem child_move (j : J) :
    familyNorm T w (average T D (m.q j) Subtype.val m.b - m.b) ≤ 2*t :=
  avg_diff_le hw (m.b_finite hf) (m.child j).1 _ (fun a => m.drift hw hf ht a.val
    (o.list_test j a.property))

theorem child_adjoint (j : J) :
    familyNorm T w (backward T D (m.q j) Subtype.val m.b - m.b) ≤ 2*t :=
  back_diff_le hw (m.b_finite hf) (m.child j).1 _ (fun a => m.drift hw hf ht a.val
    (o.list_test j a.property))

theorem first_adjoint :
    familyNorm T w (backward T D m.p Subtype.val m.b - m.b) ≤ 2*t :=
  back_diff_le hw (m.b_finite hf) m.first.1 _ (fun a => m.drift hw hf ht a.val
    (o.center_test a.property))

theorem residual (j : J) :
    familyNorm T w (average T D (m.q j) Subtype.val (f-m.b)) ≤ 4*t := by
  rw [average_sub]
  have b := m.b_finite hf
  refine (familyNorm_triangle T w hw (m.child_finite hf j) b
    (average_finite T D b (m.q j) Subtype.val)).trans ?_
  rw [familyNorm_sub_comm T w m.b _,show 4*t = 2*t + 2*t by ring]
  exact add_le_add (m.child_close hw hf ht j) (m.child_move hw hf ht j)

theorem child_twice (j : J) :
    familyNorm T w (backward T D (m.q j) Subtype.val (m.childAvg j) - m.b) ≤ 4*t := by
  have b := m.b_finite hf
  refine (familyNorm_triangle T w hw (backward_finite T D (m.child_finite hf j) _ _)
    (backward_finite T D b (m.q j) Subtype.val) b).trans ?_
  rw [show 4*t = 2*t + 2*t by ring]
  refine add_le_add ?_ (m.child_adjoint hw hf ht j)
  exact (average_sub_norm D w hw (m.child j).1 (fun a => a.val⁻¹)
    (m.child_finite hf j) b).trans (m.child_close hw hf ht j)

theorem on_piece {h : Vectors T I} (hh : ∀ i, FiniteVec T (h i))
    (h0 : 0 ≤ h) (le : h ≤ f) (hn : familySq T w h ≤ 1) (j : J) :
    familySq T w (average T D (m.q j) Subtype.val h) ≤ familyPair T w m.b h + 4*t := by
  have cp := child_pair D w hw (m.child j).1 Subtype.val hf hh h0 le
  refine cp.trans ?_
  let y := backward T D (m.q j) Subtype.val (m.childAvg j)
  have hy : ∀ i, FiniteVec T (y i) :=
    backward_finite T D (m.child_finite hf j) _ _
  have bound := familyPair_le T w hw (f := y-m.b) (fun i => (hy i).sub (m.b_finite hf i)) hh
  have bound' := (le_abs_self _).trans (bound.trans (mul_le_mul (m.child_twice hw hf ht j)
    (norm_of_unit hn) (familyNorm_nn T w h) (by positivity)))
  rw [familyPair_sub_left T w hy (m.b_finite hf),mul_one] at bound'
  exact sub_le_iff_le_add'.mp bound'

end Minima
#print axioms Minima.drift
#print axioms Minima.residual
#print axioms Minima.on_piece
end ConcreteF.TriEnergy.Tree
