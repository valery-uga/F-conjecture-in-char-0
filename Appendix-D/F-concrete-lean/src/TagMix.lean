import TagScalarAdd

/-! Uniform averages of whole place families preserve the summed motion bound. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.Confine (share weight_law)
open ConcreteF.TriEnergy.Positive (Family)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 800000
set_option maxRecDepth 4300
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {I S : Type} [Fintype I] [Nonempty I] [Fintype S] {T : Table Ground}
    {X : S → Finset (Posn Ground)} {f : I → S → T.Point → ℝ} {η : ℝ}

theorem sum_means {z : I → S → ℝ} {a : ℝ} (h : ∀ i, ∑ v, z i v ≤ a) :
    ∑ v, wgt (share I) (fun i => z i v) ≤ a := by
  have eq : ∑ v, wgt (share I) (fun i => z i v) =
      wgt (share I) (fun i => ∑ v, z i v) := by
    unfold wgt
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  exact eq.le.trans ((weight_law I).le h)

def blend (T : Table Ground) (f : I → S → T.Point → ℝ) (v : S) :=
  mix T (share I) (fun i => f i v)

theorem blend_family (a : ∀ i, Family T (f i) X η) : Family T (blend T f) X η := by
  choose r hr dr using fun i => (a i).motion
  have law := weight_law I
  refine ⟨fun v => finiteVec_mix T _ (fun i => (a i).finite v),
    fun v => mix_nn T law (fun i => (a i).pos v),?_,
    fun v => wgt (share I) (fun i => r i v),?_,?_⟩
  · exact (Finset.sum_le_sum (fun v _ =>
      sqNorm_mix_le T law (fun i => (a i).finite v))).trans
      (sum_means (z:=fun i v => sqNorm T (f i v)) (fun i => (a i).size))
  · exact (Finset.sum_le_sum (fun v _ => IsLaw.square law (fun i => r i v))).trans
      (sum_means (z:=fun i v => (r i v)^2) hr)
  intro v p hp
  unfold blend
  rw [shift_mix,←mix_sub]
  exact (rootNorm_mix_le T law (fun i => (((a i).finite v).shift p).sub ((a i).finite v))).trans
    (wgt_mono law.nn (fun i => dr i v p hp))

theorem blend_high (a : ∀ i, Family T (f i) X η) (i : I) (v : S) (l : T.Point) :
    f i v l / (Fintype.card I:ℝ) ≤ blend T f v l := by
  rw [div_eq_mul_inv,mul_comm]
  exact Finset.single_le_sum (f:=fun j => share I j * f j v l)
    (fun j _ => mul_nonneg ((weight_law I).nn j) ((a j).pos v l)) (Finset.mem_univ i)

#print axioms blend_family
end ConcreteF.Windows.Regular
