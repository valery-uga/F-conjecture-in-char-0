import VecTreePair

/-!
# The expanded horizontal-pair energy

On nonzero differences the integrand is a coefficient of the dilation
representation, evaluated at their ratio. It has absolute value at most
one, including the cases of zero arguments. A ratio which differs from
a specified target by a tested multiplier makes an error at most 2t.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k I A : Type*} [Field k] [Fintype I] [Fintype A]
    {T : Table k} {m c : I → k} {w : I → ℝ} {b : Vectors T I}

def scaled (T : Table k) (m c : I → k) (r : k) (b : Vectors T I) : Vectors T I :=
  fun i => dilate T (m i) (c i) r (b i)

def cross (T : Table k) (m c : I → k) (w : I → ℝ) (b : Vectors T I) (r s : k) :=
  familyPair T w (scaled T m c r b) (scaled T m c s b)

def corr {G : Type*} [Group G] (T : Table k) (D : I → G →* Posn k)
    (w : I → ℝ) (b : Vectors T I) (y : G) :=
  familyPair T w (move T D y b) b

omit [Fintype I] in
theorem scaled_unit (T : Table k) (m c : I → k) (g : kˣ) (b : Vectors T I) :
    scaled T m c (g:k) b = move T (action m c) g b := by
  funext i
  exact dilate_unit _ _ _ _ _

theorem cross_ratio (T : Table k) (m c : I → k) (w : I → ℝ) (b : Vectors T I)
    {r s : k} {y : kˣ} (hs : s ≠ 0) (h : r = s*(y:k)) :
    cross T m c w b r s = corr T (action m c) w b y := by
  let u := Units.mk0 s hs
  rw [h]
  change familyPair T w (scaled T m c ((↑(u*y) : k)) b) (scaled T m c (u:k) b) = _
  rw [scaled_unit,scaled_unit,move_mul]
  simp only [familyPair,move,pair_shift,corr]

theorem cross_abs (hw : ∀ i, 0 ≤ w i) (finite : ∀ i, FiniteVec T (b i))
    (size : familySq T w b ≤ 1) (m c : I → k) (r s : k) :
    |cross T m c w b r s| ≤ 1 := by
  have fin (a : k) : ∀ i, FiniteVec T (scaled T m c a b i) :=
    fun i => dilate_finite T (finite i) _ _ _
  have small (a : k) : familyNorm T w (scaled T m c a b) ≤ 1 :=
    norm_of_unit ((wgt_mono hw fun i => dilate_sq T (m i) (c i) a (b i)).trans size)
  exact (familyPair_le T w hw (fin r) (fin s)).trans
    ((mul_le_mul (small r) (small s) (familyNorm_nn _ _ _) zero_le_one).trans_eq (one_mul _))

section
variable {G : Type*} [Group G] (D : I → G →* Posn k)

theorem corr_abs (hw : ∀ i, 0 ≤ w i) (finite : ∀ i, FiniteVec T (b i))
    (size : familySq T w b ≤ 1) (y : G) : |corr T D w b y| ≤ 1 := by
  refine (familyPair_le T w hw (move_finite T D finite y) finite).trans ?_
  rw [move_norm,← sq,familyNorm_sq T w hw]
  exact size

theorem corr_diff (hw : ∀ i, 0 ≤ w i) (finite : ∀ i, FiniteVec T (b i))
    (size : familySq T w b ≤ 1) (y x : G) :
    |corr T D w b (y*x) - corr T D w b y| ≤ familyNorm T w (move T D x b - b) := by
  have f := move_finite T D finite
  rw [corr,corr,← familyPair_sub_left T w (f _) (f _) b]
  refine (familyPair_le T w hw (f := move T D (y*x) b - move T D y b)
    (fun i => (f _ i).sub (f _ i)) finite).trans ?_
  rw [move_mul, ← move_sub, move_norm]
  exact mul_le_of_le_one_right (familyNorm_nn _ _ _) (norm_of_unit size)

end

theorem pairEnergy_triple (T : Table k) (m c : k) (q : A → ℝ) (x : A → k)
    {f : T.Point → ℝ} (hf : FiniteVec T f) :
    pairEnergy T q x m c f =
      av q q q fun r s u =>
        pair T (dilate T m c (x s-x r) f) (dilate T m c (x u-x r) f) := by
  unfold pairEnergy av
  refine wgt_congr _ fun r => ?_
  let y (s : A) := dilate T m c (x s-x r) f
  have hy (s : A) : FiniteVec T (y s) := dilate_finite T hf _ _ _
  rw [← pair_self,pair_mix_left T q hy]
  exact wgt_congr _ fun _ => pair_mix_right T _ q hy

theorem pairTest_triple {z : k} {e : ℕ} {t : ℝ} (q : ScalarLaw z e t)
    {b : Vectors T (Fin 2)} (finite : ∀ i, FiniteVec T (b i)) :
    pairTest T q b =
      av q.p q.p q.p (fun r s u => cross T (pairM k) (pairC k) pairWeight b
        (s.val-r.val) (u.val-r.val)) := by
  unfold pairTest rowTest energy
  simp only [← pairEnergy_eq T q.law,pairEnergy_triple T _ _ q.p _ (finite _)]
  exact av_fubini pairWeight q.p q.p q.p
    (fun i r s u => pair T
      (dilate T (pairM k i) (pairC k i) (s.val-r.val) (b i))
      (dilate T (pairM k i) (pairC k i) (u.val-r.val) (b i)))

#print axioms cross_ratio
#print axioms corr_diff
#print axioms pairTest_triple
end ConcreteF.TriEnergy.Tree
