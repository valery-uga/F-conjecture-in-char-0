import LinearPlaces

/-! Combining the two row families at each place while retaining the summed drift. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
noncomputable section
namespace ConcreteF.Windows.Initial

variable {T : Table Ground} {I : Type} [Fintype I]
  {f g : I → T.Point → ℝ} {X Y Z : I → Finset (Posn Ground)} {η : ℝ}

def halfPair (f g : I → T.Point → ℝ) (i : I) := (1/2:ℝ) • (f i + g i)

theorem half_family (a : Family T f X η) (b : Family T g Y η)
    (left : ∀ i, Z i ⊆ X i) (right : ∀ i, Z i ⊆ Y i) :
    Family T (halfPair f g) Z η := by
  refine ⟨fun i => ((a.finite i).add (b.finite i)).smul _,
    fun i => smul_nonneg (by norm_num) (add_nonneg (a.pos i) (b.pos i)),?_,?_⟩
  · have one (i : I) : sqNorm T (halfPair f g i) ≤ (sqNorm T (f i)+sqNorm T (g i))/2 := by
      have l := sqNorm_nn T (f i-g i)
      rw [sqNorm_sub T (a.finite i) (b.finite i)] at l
      rw [halfPair,sqNorm_smul,sqNorm_add T (a.finite i) (b.finite i)]
      linarith only [l]
    refine (Finset.sum_le_sum (fun i _ => one i)).trans ?_
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    linarith only [a.size,b.size]
  obtain ⟨r,hr,dr⟩ := a.motion
  obtain ⟨s,hs,ds⟩ := b.motion
  refine ⟨fun i => (r i+s i)/2,?_,?_⟩
  · have one (i : I) : ((r i+s i)/2)^2 ≤ ((r i)^2+(s i)^2)/2 := by
      nlinarith only [sq_nonneg (r i-s i)]
    refine (Finset.sum_le_sum (fun i _ => one i)).trans ?_
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    linarith only [hr,hs]
  intro i h mem
  rw [halfPair,shift_smul,← smul_sub,shift_add,add_sub_add_comm,rootNorm_smul,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have z := rootNorm_add_le T (((a.finite i).shift h).sub (a.finite i))
    (((b.finite i).shift h).sub (b.finite i))
  linarith only [z,dr i h (left i mem),ds i h (right i mem)]

#print axioms half_family
end ConcreteF.Windows.Initial
