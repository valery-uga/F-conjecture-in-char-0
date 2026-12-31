import ObserveFinite

/-! Minimize the whole tuple of color indicators at a chart, using one
law for every coordinate. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
variable {k I : Type*} [Field k] [Fintype I] {T : Table k} {g : Posn k}
    {f : I → T.Point → ℝ} {S U : Finset (RatFunc k)}

def average (T : Table k) (g : Posn k) (f : I → T.Point → ℝ)
    (S : Finset (RatFunc k)) (q : ↥S → ℝ) :=
  fun i => avgShift T q (fun a => translateAt g a.val) (f i)

structure Projection (T : Table k) (g : Posn k) (f : I → T.Point → ℝ)
    (S : Finset (RatFunc k)) where
  q : ↥S → ℝ
  law : IsLaw q
  best : ∀ p : ↥S → ℝ, IsLaw p →
    familySq T (fun _ => 1) (average T g f S p - average T g f S q) ≤
    familySq T (fun _ => 1) (average T g f S p) - familySq T (fun _ => 1) (average T g f S q)

theorem projection (g : Posn k) (hf : ∀ i, FiniteVec T (f i)) (h : 0 ∈ S) :
    Nonempty (Projection T g f S) := by
  let : Nonempty ↥S := ⟨⟨0,h⟩⟩
  obtain ⟨q,hq,good⟩ := family_minimum T (fun _ => 1) (fun _ => zero_le_one)
    (fun a : ↥S => fun i => shift T (translateAt g a.val) (f i))
    (fun _ i => (hf i).shift _)
  exact ⟨⟨q,hq,good⟩⟩

namespace Projection

def out (p : Projection T g f S) := average T g f S p.q
def value (p : Projection T g f S) := familySq T (fun _ => 1) p.out

theorem finite (p : Projection T g f S) (hf : ∀ i, FiniteVec T (f i)) (i : I) :
    FiniteVec T (p.out i) := finiteVec_avgShift T _ _ (hf i)

theorem le (p : Projection T g f S) (hf : ∀ i, FiniteVec T (f i)) :
    p.value ≤ familySq T (fun _ => 1) f := by
  refine (familySq_mix_le T (fun _ => 1) (fun _ => zero_le_one) p.law
    (V:=fun a : ↥S => fun i => shift T (translateAt g a.val) (f i))
    (fun _ i => (hf i).shift _)).trans ?_
  exact p.law.le fun _ => by simp only [familySq,sqNorm_shift]; exact le_rfl

theorem moved (p : Projection T g f S) (z : Projection T g f U)
    (a : RatFunc k) (inc : ∀ b ∈ S, a+b ∈ U) :
    familySq T (fun _ => 1) ((fun i => shift T (translateAt g a) (p.out i))-z.out)
      ≤ p.value - z.value := by
  let L : ↥S → ↥U := fun b => ⟨a+b.val,inc _ b.property⟩
  have eq : average T g f U (Tree.transfer p.q L) =
      fun i => shift T (translateAt g a) (p.out i) := by
    funext i
    rw [average,Common.avg_transfer,out,average,avgShift,avgShift,shift_mix]
    simp only [L,translateAt,ofAdd_add,map_mul,shift_mul]
  have prev := z.best _ (Tree.transfer_law p.law L)
  rw [eq] at prev
  simpa only [value,out,familySq,sqNorm_shift] using prev

#print axioms moved
end Projection
end ConcreteF.Windows.Observe
