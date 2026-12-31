import ObserveFactors

/-! A half-step of an average controls the mean squared displacement. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k G A : Type*} [Field k] [CommGroup G] [Fintype A] {T : Table k}
    (D : G →* Posn k) {q : A → ℝ} {f : T.Point → ℝ}
variable {D} {B : Op G} {w : A → G} {n : ℕ}

structure Resolves (T : Table k) (D : G →* Posn k) (q : A → ℝ)
    (w : A → G) (n : ℕ) (B : Op G) : Prop where
  split : ∃ x y z : A → G, (∀ a, w a = x a*y a*z a) ∧
    Factor T D B (half q x ^ n) ∧ Factor T D B (half q y ^ n) ∧ Factor T D B (half q z ^ n)

theorem Resolves.bound (h : Resolves T D q w n B) (hq : IsLaw q) (hf : FiniteVec T f) :
    sqNorm T (applyOp T D B (f - applyOp T D (P q w) f)) ≤
      36/(n+1:ℝ) * sqNorm T f := by
  obtain ⟨x,y,z,eq,hx,hy,hz⟩ := h.split
  rw [map_sub,apply_comm T D B (P q w),←rootNorm_sq,rootNorm_sub_comm,rootNorm_sq]
  refine (triple_error D hq (apply_finite T D B hf) w x y z eq).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hx.control hq hf) (hy.control hq hf)) (hz.control hq hf))
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  ring

variable {I : Type*} {C : I → Type*} [∀ i, Fintype (C i)]

theorem product_form (D : G →* Posn k) (p : ∀ i, C i → ℝ) (x : ∀ i, C i → G)
    (S : Finset I) (hf : FiniteVec T f) :
    form T D (∏ i ∈ S, R (p i) (x i)) f =
      sqNorm T (applyOp T D (∏ i ∈ S, P (p i) (x i)) f) := by
  induction S using Finset.induction_on generalizing f with
  | empty => rw [Finset.prod_empty,Finset.prod_empty,form_one,apply_one]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,form_R_mul T D _ _ _ hf,
      ih (apply_finite T D _ hf),←apply_mul,mul_comm]

#print axioms Resolves.bound
#print axioms product_form
end ConcreteF.Windows.Observe
