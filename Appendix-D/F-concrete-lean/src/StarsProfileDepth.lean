import StarsProfileCounts
import StarsRows
import Growth

/-!
# Finite shifts allowed at one candidate row scale

Starting at size s, stage j uses the scalar expressions of depth
P^[2j](s). It permits requests one P-step beyond that support. Another
step suffices for all sums with a support element. This construction is
independent of the measure, the vector, and the selected coefficients.
-/
open scoped Classical BigOperators
open Function
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.LabelHeight
open ExplicitCurve (P E repeatFn)
noncomputable section
namespace ConcreteF.Row

variable {k H D : Type*} [Field k] [Fintype H]
variable {w : k} {d s j : ℕ}

def scalars (w : k) (d : ℕ) :=
  (opSet w d).preimage RatFunc.C RatFunc.C_injective.injOn

theorem scalar_iff {x : k} : x ∈ scalars w d ↔ RatFunc.C x ∈ opSet w d := by
  rw [scalars, Finset.mem_preimage]

theorem scalar_mono (w : k) (h : d ≤ s) : scalars w d ⊆ scalars w s :=
  fun _ hx => scalar_iff.mpr (opSet_mono w h (scalar_iff.mp hx))

theorem scalar_zero (w : k) (d : ℕ) : 0 ∈ scalars w d :=
  scalar_iff.mpr (by rw [map_zero]; exact opSet_zero _ _)

def grade (s j : ℕ) := repeatFn P.eval (2*j) s

theorem grade_start (s j : ℕ) : s ≤ grade s j :=
  ExplicitCurve.repeat_size_grows P _ _

theorem grade_next (s j : ℕ) : grade s (j+1) = P (P (grade s j)) := by
  rw [grade, mul_add, mul_one]
  rfl

theorem grade_limit (hs : 100 ≤ s) (hj : j < s) :
    P (grade s j) ≤ E s := by
  have h2 := Nat.mul_le_mul_right s (show 2 ≤ s by omega)
  rw [← sq] at h2
  have hpow := Nat.pow_le_pow_right (by omega : 0 < s) (show 2 ≤ s by omega)
  exact ExplicitCurve.repeat_size P P (ExplicitCurve.srefl _)
    (show 2*j+1 ≤ s^s by omega) (le_refl _)

theorem depth_room (d : ℕ) : d+1 ≤ P d :=
  (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.le_self_pow (by decide : 20 ≠ 0) d).trans
      (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)))

theorem room (hd : 100 ≤ d) : d+d^2+10 ≤ P d := by
  have h1 := Nat.mul_le_mul_right d hd
  have h2 := Nat.mul_le_mul_right (d^2) hd
  rw [← sq] at h1
  rw [← pow_succ' d 2, show (2:ℕ)+1 = 3 from rfl] at h2
  have h3 := Nat.pow_le_pow_right (by omega : 0 < d) (by decide : 3 ≤ 20)
  exact (show d+d^2+10 ≤ d^20 by omega).trans
    (Nat.lt_two_pow_self.le.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))

def basePoint (o v h : RatFunc k) (a t : k) := o + RatFunc.C a * v + RatFunc.C t * h

def motion (h : RatFunc k) (s : k) := translation (RatFunc.C s * h)

theorem motion_add (h : RatFunc k) (s t : k) :
    motion h (s+t) = motion h s * motion h t := by
  simp only [motion, map_add, add_mul, translation_add]

theorem motion_at (o v h : RatFunc k) (a t s : k) :
    motion h s (basePoint o v h a t) = basePoint o v h a (s+t) := by
  rw [motion, translation_apply, basePoint, basePoint, map_add,add_mul]
  abel

theorem basePoint_mem {o v h : RatFunc k} {a t : k}
    (ho : o ∈ opSet w d) (hv : v ∈ opSet w d) (hh : h ∈ opSet w d)
    (ha : RatFunc.C a ∈ opSet w d) (ht : RatFunc.C t ∈ opSet w d) :
    basePoint o v h a t ∈ opSet w (d+3) :=
  opSet_add (opSet_add (opSet_mono _ (Nat.le_succ _) ho) (opSet_mul ha hv))
    (opSet_mono _ (Nat.le_succ _) (opSet_mul ht hh))

theorem rest_small {r : H → k} {x : D → k} (hd : 100 ≤ d) (hn : Fintype.card H ≤ d)
    (hr : ∀ i, RatFunc.C (r i) ∈ opSet w d) (hx : ∀ u, RatFunc.C (x u) ∈ opSet w d)
    (i : H) (S : Finset (H × H)) (u : Config H D) :
    RatFunc.C (∑ a ∈ S, coeff r i a * x (u a)) ∈ opSet w (P d) := by
  rw [map_sum]
  have m : S.card ≤ d^2 := by
    apply (Finset.card_le_univ _).trans
    rw [Fintype.card_prod,sq]
    exact Nat.mul_le_mul hn hn
  refine opSet_mono _ (show d+3+S.card ≤ P d by have := room hd; omega)
    (CRT.sum_depth w (d+3) S _ ?_)
  intro a _
  rw [coeff,map_mul,map_div₀,map_sub,map_sub]
  exact opSet_mul (opSet_div (opSet_sub (hr _) (hr _)) (opSet_sub (hr _) (hr _)))
    (opSet_mono _ (by omega) (hx _))

theorem line_affine_runs (o v h : RatFunc k) (r : H → k) (x : D → k)
    (u : Config H D) :
    ∃ b l, ∀ i, runs b l (basePoint o v h (r i) (line r x i u)) := by
  obtain ⟨b,m,eq⟩ := line_affine r x u
  refine ⟨o+RatFunc.C b*h, v+RatFunc.C m*h,fun i => ⟨r i,?_⟩⟩
  rw [basePoint,eq,map_add,map_mul]
  ring

def allowed (w : k) (s : ℕ) (h : RatFunc k) (j : ℕ) :=
  (scalars w (P (grade s j))).image (motion h)

def stage (w : k) (s j : ℕ) := scalars w (grade s j)

theorem stages_nonempty (w : k) (s j : ℕ) : (stage w s j).Nonempty :=
  ⟨0, scalar_zero _ _⟩

theorem stages_le (w : k) (s j : ℕ) : stage w s j ⊆ stage w s (j+1) :=
  scalar_mono w (by rw [grade_next]; exact (P.grows _).trans (P.grows _))

theorem stages_requested (w : k) (s : ℕ) (h : RatFunc k) (j : ℕ)
    (g : Posn k) (hg : g ∈ allowed w s h j) (u : k) (hu : u ∈ stage w s j) :
    ∃ t ∈ stage w s (j+1), motion h t = g * motion h u := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
  refine ⟨a+u, ?_, motion_add _ _ _⟩
  rw [stage,grade_next,scalar_iff,map_add]
  exact opSet_mono _ (depth_room _) (opSet_add (scalar_iff.mp ha)
    (opSet_mono _ (P.grows _) (scalar_iff.mp hu)))

#print axioms grade_limit
#print axioms stages_requested
#print axioms rest_small
end ConcreteF.Row
