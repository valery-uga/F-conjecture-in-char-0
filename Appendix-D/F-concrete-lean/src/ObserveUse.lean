import ObserveWindow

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

theorem window_test (v : AbsoluteValue k ℝ) (b : BasisData h w (Fin m))
    (samples : 12 ≤ e*m) (powers : 36*(m:ℝ)^3 ≤ e*(n+1:ℝ))
    (hR : 0 ≤ R) (hr : 0 ≤ r)
    (cap : ∀ i j l, cost v (b.p i) (b.p j) (b.p l) ≤ R)
    (small : ∀ a, v (b.x a) ≤ r ∧ v (b.y a) ≤ r ∧ v (b.z a) ≤ r)
    (room : 2 * (m:ℝ)^2 * n * (R*r) ≤ τ) (lt : τ < 1)
    {M ε : ℝ} {a c d : k} {linear starred : Bool}
    (ha : v a ≤ M) (hc : v c ≤ M) (hd : v d ≤ M)
    (lin : linear = true → a = 0) (star : ∀ i, starred = true → b.t i = 0)
    (le : τ ≤ ε) (price : 11*τ*M ≤ ε)
    (param : ∀ i, v ((b.s i).val-1) ≤ τ ∧ v (b.t i) ≤ τ)
    (diff : ∀ i (u z : Draw A (Fin m) n), v (b.delta i u z) ≤ τ →
      rootNorm T (shift T (translateAt g (C (b.delta i u z)*b.line i)) Y - Y) ≤ 2*δ)
    (move : ∀ i (u z : Draw A (Fin m) n) (s : kˣ), s.val = 1 + b.delta i u z →
      let y := fixAt (poly a c d) (b.s i) (b.t i) s
      ChartMotion v ε linear starred y → rootNorm T (shift T (g*y*g⁻¹) f - f) ≤ δ) :
    Nonempty (Test T f Y g (poly a c d) h w e δ m n) :=
  local_test v b samples powers hR hr cap small room lt diff fun i u z s eq hs =>
    move i u z s eq (in_window v hs (param i).1 (param i).2 lt.le ha hc hd lin (star i) le price)

#print axioms window_test
end ConcreteF.Windows.Observe
