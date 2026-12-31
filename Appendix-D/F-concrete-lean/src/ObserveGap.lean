import ObserveProjection

/-! Minimize the whole tuple of color indicators at a chart, using one
law for every coordinate. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
variable {k I : Type*} [Field k] [Fintype I] {T : Table k} {g : Posn k}
    {f : I → T.Point → ℝ} {S U : Finset (RatFunc k)}
namespace Projection
variable (p : Projection T g f S) (z : Projection T g f U)

theorem base (inc : S ⊆ U) :
    familySq T (fun _ => 1) (p.out-z.out) ≤ p.value-z.value := by
  have h := p.moved z 0 (fun b hb => by rw [zero_add]; exact inc hb)
  have one : translateAt g 0 = 1 := by rw [translateAt,ofAdd_zero,map_one]
  simpa only [one,shift_one] using h

theorem gap (inc : S ⊆ U) : 0 ≤ p.value-z.value :=
  (familySq_nonneg T _ (fun _ => zero_le_one) _).trans (p.base z inc)

theorem drift (hf : ∀ i, FiniteVec T (f i)) (inc : S ⊆ U)
    (a : RatFunc k) (ha : ∀ b ∈ S, a+b ∈ U) (i : I) :
    rootNorm T (shift T (translateAt g a) (p.out i) - p.out i) ≤
      2*Real.sqrt (p.value-z.value) := by
  have left := rootNorm_le_familyNorm T
    ((fun j => shift T (translateAt g a) (p.out j))-z.out) i
  have right := rootNorm_le_familyNorm T (p.out-z.out) i
  have l := left.trans (Real.sqrt_le_sqrt (p.moved z a ha))
  have r := right.trans (Real.sqrt_le_sqrt (p.base z inc))
  have tr := rootNorm_triangle T ((p.finite hf i).shift (translateAt g a)) (z.finite hf i) (p.finite hf i)
  rw [rootNorm_sub_comm T (z.out i) (p.out i)] at tr
  rw [two_mul]
  exact tr.trans (add_le_add l r)

#print axioms drift
end Projection
end ConcreteF.Windows.Observe
