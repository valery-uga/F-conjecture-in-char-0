import ObserveChartBound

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
variable {T : Table k} {f Y : T.Point → ℝ} {e δ : ℝ}

def translateAt (g : Posn k) (a : RatFunc k) := act g (ofAdd a)

theorem translate_diff (g : Posn k) (a b : RatFunc k) :
    (translateAt g a)⁻¹ * translateAt g b = translateAt g (b-a) := by
  rw [translateAt,translateAt,translateAt,sub_eq_neg_add,ofAdd_add,ofAdd_neg,map_mul,map_inv]

theorem translate_bit (T : Table k) (g : Posn k) (a x : RatFunc k) (c : Fin 4) :
    shift T (translateAt g a) (bit T (g x) c) = bit T (g (x+a)) c := by
  rw [bit_shift]
  change bit T ((g * translation a * g⁻¹) (g x)) c = _
  simp only [Equiv.Perm.mul_apply]
  rw [show g⁻¹ (g x) = x from g.symm_apply_apply _,translation_apply,add_comm]

structure Test (T : Table k) (f Y : T.Point → ℝ) (g : Posn k) (x h : RatFunc k)
    (w : A → RatFunc k) (e δ : ℝ) (m n : ℕ) where
  basis : BasisData h w (Fin m)
  samples : 12 ≤ e*m
  powers : 36*(m:ℝ)^3 ≤ e*(n+1:ℝ)
  diff : ∀ i (u v : Draw A (Fin m) n), rootNorm T
    (shift T (translateAt g (C (basis.delta i u v) * basis.line i)) Y - Y) ≤ 2*δ
  move : ∀ i (u v : Draw A (Fin m) n), ∃ r : kˣ, r.val = 1 + basis.delta i u v ∧
    rootNorm T (shift T (g*fixAt x (basis.s i) (basis.t i) r*g⁻¹) f - f) ≤ δ

theorem Test.bound [Fintype A] {m : ℕ} {g : Posn k} {x h : RatFunc k} {w : A → RatFunc k}
    (test : Test T f Y g x h w e δ m n) {q : A → ℝ} (hq : IsLaw q)
    (hf : FiniteVec T f) (he : 0 ≤ e) (hd : 0 ≤ δ) (c : Fin 4)
    (eq : Y = avgShift T q (fun a => translateAt g (w a)) (f * bit T (g x) c))
    (ds : ∀ a, rootNorm T (shift T (translateAt g (w a)) Y - Y) ≤ 2*δ) :
    let ξ := f * bit T (g x) c
    pair T ξ (shift T (translateAt g h) ξ) ≤
      sqNorm T Y + 2*e*sqNorm T ξ + 14*(rootNorm T ξ * δ) :=
  test.basis.bound (n:=n) hq hf he hd (by simpa using test.samples)
    (by simpa using test.powers) g x c eq ds test.diff test.move

#print axioms Test.bound
end ConcreteF.Windows.Observe
