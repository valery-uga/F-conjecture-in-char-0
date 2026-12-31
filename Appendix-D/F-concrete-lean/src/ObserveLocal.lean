import ObserveScale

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
variable {m : ℕ} {h : RatFunc k} {w : A → RatFunc k} {r R τ : ℝ}
    {g : Posn k} {x : RatFunc k}

theorem local_test (v : AbsoluteValue k ℝ) (b : BasisData h w (Fin m))
    (samples : 12 ≤ e*m) (powers : 36*(m:ℝ)^3 ≤ e*(n+1:ℝ))
    (hR : 0 ≤ R) (hr : 0 ≤ r)
    (cap : ∀ i j l, cost v (b.p i) (b.p j) (b.p l) ≤ R)
    (small : ∀ a, v (b.x a) ≤ r ∧ v (b.y a) ≤ r ∧ v (b.z a) ≤ r)
    (room : 2 * (m:ℝ)^2 * n * (R*r) ≤ τ) (lt : τ < 1)
    (diff : ∀ i (u z : Draw A (Fin m) n), v (b.delta i u z) ≤ τ →
      rootNorm T (shift T (translateAt g (C (b.delta i u z)*b.line i)) Y - Y) ≤ 2*δ)
    (move : ∀ i (u z : Draw A (Fin m) n) (s : kˣ), s.val = 1 + b.delta i u z →
      v (s.val-1) ≤ τ → rootNorm T (shift T (g*fixAt x (b.s i) (b.t i) s*g⁻¹) f - f) ≤ δ) :
    Nonempty (Test T f Y g x h w e δ m n) := by
  have width (i) (u z : Draw A (Fin m) n) : v (b.delta i u z) ≤ τ := by
    refine (scale v b hR hr cap small i u z).trans ?_
    rwa [Fintype.card_fin]
  refine ⟨⟨b,samples,powers,fun i u z => diff i u z (width i u z),?_⟩⟩
  intro i u z
  obtain ⟨s,eq⟩ := unit_of_small v ((width i u z).trans_lt lt)
  exact ⟨s,eq,move i u z s eq (by rw [eq,add_sub_cancel_left]; exact width i u z)⟩

#print axioms local_test
end ConcreteF.Windows.Observe
