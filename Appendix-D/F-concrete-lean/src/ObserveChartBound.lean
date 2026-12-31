import ObserveCharts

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
open ConcreteF.TriEnergy.Spectral
namespace BasisData
variable [Fintype A] {T : Table k} {f Y : T.Point → ℝ} {h : RatFunc k} {w : A → RatFunc k}
    {e δ : ℝ} {q : A → ℝ}

def delta (b : BasisData h w I) (i : I) (u v : Draw A I n) :=
  total (b.parts i) v - total (b.parts i) u

theorem bound (b : BasisData h w I) (hq : IsLaw q) (hf : FiniteVec T f)
    (he : 0 ≤ e) (hd : 0 ≤ δ) (samples : 12 ≤ e * Fintype.card I)
    (powers : 36 * (Fintype.card I:ℝ)^3 ≤ e * (n+1:ℝ))
    (g : Posn k) (x : RatFunc k) (c : Fin 4)
    (eq : Y = avgShift T q (fun a => act g (ofAdd (w a))) (f * bit T (g x) c))
    (ds : ∀ a, rootNorm T (shift T (act g (ofAdd (w a))) Y - Y) ≤ 2*δ)
    (diff : ∀ i (u v : Draw A I n), rootNorm T
      (shift T (act g (ofAdd (C (b.delta i u v) * b.line i))) Y - Y) ≤ 2*δ)
    (move : ∀ i (u v : Draw A I n), ∃ r : kˣ, r.val = 1 + b.delta i u v ∧
      rootNorm T (shift T (g*fixAt x (b.s i) (b.t i) r*g⁻¹) f - f) ≤ δ) :
    let ξ := f * bit T (g x) c
    pair T ξ (shift T (act g (ofAdd h)) ξ) ≤
      sqNorm T Y + 2*e*sqNorm T ξ + 14*(rootNorm T ξ * δ) := by
  intro ξ
  refine experiment (D:=act g) hq (fun a => ofAdd (w a)) (hf.mul_right (bit T (g x) c))
    (fun i => along (b.line i) (b.parts i)) n b.split he hd samples powers ?_ ds
    (act g (ofAdd h)) (fun i => ofAdd (b.line i)) ?_ ?_
  · rw [apply_P]
    exact eq
  · intro i u v
    rw [difference]
    exact diff i u v
  intro i u v
  obtain ⟨r,hr,dr⟩ := move i u v
  exact realize hf g x h c (b.s i) (b.t i) (b.parts i) u v r hr dr

#print axioms bound
end BasisData
end ConcreteF.Windows.Observe
