import RayMatrixCover
import RayMatrixChange

/-! # Applying the cover to one orientation of the ratio kernel -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Tree ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {k : Type*} [Field k] {X H Z : Law k} {K : k → k → ℝ}
  {a b : k → ℝ} {x : k} {δ : ℝ} {D M : ℕ}

def moved (K : k → k → ℝ) (x : k) := fun h z => K h (z-x)

theorem move_op (hk : Kernel K) (ha : Bounded a 2) (tr : Trans Z (δ^2) x) (h : k) :
    |op Z K (tau x a) h - op Z (moved K x) a h| ≤ 2*δ^2 := by
  let g := fun z => K h (z-x) * a z
  have hg : Bounded g 2 := by
    intro z
    unfold g
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hk _ _)).trans (ha _)
  have q := Change.bound tr (by norm_num : (0:ℝ) < 2) hg
  change |Z.avg (fun z => g (z+x)) - Z.avg g| ≤ _ at q
  simp only [g,add_sub_cancel_right] at q
  exact q

theorem move_sq (H : Law k) (hk : Kernel K) (ha : Bounded a 2) (tr : Trans Z (δ^2) x) :
    opSq H Z K (tau x a) ≤ opSq H Z (moved K x) a + 8*δ^2 := by
  refine avg_plus H fun h _ => ?_
  have p := diff_square (op_bound Z hk (a := tau x a) (fun i => ha _) h)
    (op_bound Z (K := moved K x) (fun i j => hk i (j-x)) ha h) (move_op hk ha tr h)
  linarith only [(abs_le.mp p).2]

theorem net (H : Law k) (count : Counts δ D M) (hk : Kernel K)
    (tr : ∀ x ∈ X.support, Trans Z (δ^2) x) :
    ∃ code : (k → ℝ) → Cells D D, ∀ a b, UnitBound a → UnitBound b →
      code a = code b → dSq X H Z K (a-b) ≤ 17*δ^2 := by
  let W := fun i : ↥X.support × ↥H.support => fun j : ↥Z.support =>
    moved K i.1.val i.2.val j.val
  let pull := fun a : k → ℝ => fun i : ↥Z.support => a i.val
  have hd : 0 < D := by
    by_contra! v
    have c := count.dim
    rw [show D = 0 by omega, Nat.cast_zero,zero_mul] at c
    linarith
  obtain ⟨c,close⟩ := code_matrix Z.law (tensor_law X.law H.law) hd count.dim W
    (fun i j => hk _ _)
  refine ⟨fun a => c (pull a),fun a b ha hb eq => ?_⟩
  have h := close (pull a) (pull b) (fun j => ha _) (fun j => hb _) eq
  rw [energy,tensor_wgt] at h
  have old : X.avg (fun x => opSq H Z (moved K x) (a-b)) ≤ 9*δ^2 := by
    simp only [opSq,op_sub]
    exact h
  have change : dSq X H Z K (a-b) ≤ X.avg (fun x => opSq H Z (moved K x) (a-b)) + 8*δ^2 :=
    avg_plus X fun x hx => move_sq H hk (bounded_sub ha hb) (tr x hx)
  linarith only [old,change]

theorem tau_sub (s : k) (a b : k → ℝ) : tau s (a-b) = tau s a - tau s b := rfl

theorem dSq_chain (X H Z : Law k) (K : k → k → ℝ) (a b c d : k → ℝ) :
    dSq X H Z K (a-d) ≤ 3*(dSq X H Z K (a-b) + dSq X H Z K (b-c) + dSq X H Z K (c-d)) := by
  simp only [dSq,opSq,tau_sub,op_sub]
  rw [← X.avg_add,← X.avg_add,← X.mul_avg]
  refine X.avg_mono fun x _ => ?_
  rw [← H.avg_add,← H.avg_add,← H.mul_avg]
  refine H.avg_mono fun h _ => ?_
  have alg (u v w z : ℝ) : (u-z)^2 ≤ 3*((u-v)^2+(v-w)^2+(w-z)^2) := by
    linarith only [sq_nonneg ((u-v)-(v-w)),sq_nonneg ((u-v)-(w-z)),sq_nonneg ((v-w)-(w-z))]
  exact alg _ _ _ _

#print axioms net
end ConcreteF.RayMatrix
