import ObserveScalar

/-! A word of motion along one direction is one scalar shift. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub)
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open Multiplicative
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 800000
variable {k I A : Type*} [Field k] [Fintype I] {n : ℕ}
theorem difference (h : RatFunc k) (a : I → I → A → k) (u v : Draw A I n) :
    (word (along h a) n u)⁻¹ * word (along h a) n v =
      ofAdd (C (total a v - total a u)*h) := by
  rw [word_total,word_total,map_sub,sub_mul,sub_eq_neg_add,ofAdd_add,ofAdd_neg]

theorem ratio (h : RatFunc k) (a : I → I → A → k) (u v : Draw A I n) :
    (word (along h a) n u)⁻¹ * (ofAdd h * word (along h a) n v) =
      ofAdd (C (1 + (total a v - total a u))*h) := by
  rw [mul_left_comm,difference,map_add,map_one,add_mul,one_mul,ofAdd_add]

theorem realize {T : Table k} {f : T.Point → ℝ} (hf : FiniteVec T f)
    (g : Posn k) (x h : RatFunc k) (c : Fin 4) (s : kˣ) (t : k)
    (a : I → I → A → k) (u v : Draw A I n) {δ : ℝ} (r : kˣ)
    (eq : r.val = 1+(total a v-total a u))
    (dg : rootNorm T (shift T (g*fixAt x s t r*g⁻¹) f - f) ≤ δ) :
    let h' := sub s t h
    let ξ := f * bit T (g x) c
    ∃ m : Posn k, m*act g (ofAdd h) = act g ((word (along h' a) n u)⁻¹ *
      (ofAdd h' * word (along h' a) n v))*m ∧ rootNorm T (shift T m ξ - ξ) ≤ δ := by
  intro h' ξ
  refine ⟨_,?_,(bit_drift hf c (fixes g x s t r)).trans dg⟩
  rw [ratio,←eq]
  exact conjugation g x s t r h

#print axioms realize
end ConcreteF.Windows.Observe
