import VecBasicMin
import VecTreeDefs
import VecClip

/-!
# One stopping stage for a tuple of table observables

The tests at a stage may depend on the entire finite support offered at
that stage. The selected probability law is shared by all observables.
The comparison does not involve the cardinality of the list of tests.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

theorem increasing_step {N : ℕ} (m : ℕ → ℝ) (hN : 0 < N)
    {b : ℝ} (lo : 0 ≤ m 0) (hi : m N ≤ N*b) :
    ∃ j < N, m (j+1) ≤ m j + b := by
  by_contra no
  have strict : ∀ n ∈ Finset.range N, b < m (n+1) - m n := by
    intro j hj
    have g := lt_of_not_ge (fun h => no ⟨j, Finset.mem_range.mp hj,h⟩)
    linarith only [g]
  have z := Finset.sum_lt_sum_of_nonempty
    (Finset.card_pos.mp ((Finset.card_range N).symm ▸ hN)) strict
  rw [Finset.sum_range_sub,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at z
  linarith only [z,lo,hi]

theorem decreasing_step {N : ℕ} (m : ℕ → ℝ) (hN : 0 < N)
    {b : ℝ} (lo : 0 ≤ m N) (hi : m 0 ≤ N*b) :
    ∃ j < N, m j ≤ m (j+1) + b := by
  let z := fun j => m 0 - m j
  obtain ⟨j,hj,step⟩ := increasing_step z hN (sub_nonneg.mpr le_rfl)
    ((sub_le_self _ lo).trans hi)
  refine ⟨j,hj,?_⟩
  unfold z at step
  linarith only [step]

variable {k : Type*} [Field k] (T : Table k)
variable {A I : Type*} [Fintype I]

theorem joint_stopping (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : I → T.Point → ℝ) (hf : ∀ i, FiniteVec T (f i))
    (S : ℕ → Finset A) (C : ℕ → Finset (Posn k)) (act : A → Posn k)
    {N : ℕ} (hN : 0 < N) (hne : ∀ j ≤ N, (S j).Nonempty)
    (hs : ∀ j < N, S j ⊆ S (j+1))
    (ht : ∀ j < N, ∀ g ∈ C j, ∀ a ∈ S j, ∃ b ∈ S (j+1), act b = g * act a)
    {e : ℝ} (he : 0 < e) (size : familySq T w f ≤ (N:ℝ)*e^2) :
    ∃ j < N, ∃ q : ↥(S j) → ℝ, IsLaw q ∧ ∀ g ∈ C j,
      familyNorm T w (fun i => shift T g (avgShift T q (fun a => act a.val) (f i)) -
        avgShift T q (fun a => act a.val) (f i)) ≤ 2*e := by
  let V (j : ℕ) (a : ↥(S j)) (i : I) := shift T (act a.val) (f i)
  have fin (j a i) : FiniteVec T (V j a i) := (hf i).shift _
  have ex (j : ℕ) : ∃ q : ↥(S j) → ℝ, j ≤ N → IsLaw q ∧
      ∀ p : ↥(S j) → ℝ, IsLaw p →
        familySq T w (familyMix T p (V j) - familyMix T q (V j)) ≤
          familySq T w (familyMix T p (V j)) - familySq T w (familyMix T q (V j)) := by
    by_cases d : j ≤ N
    · have : Nonempty ↥(S j) := (hne j d).to_subtype
      obtain ⟨q,hq⟩ := family_minimum T w hw (V j) (fin j)
      exact ⟨q,fun _ => hq⟩
    · exact ⟨0,fun h => (d h).elim⟩
  choose q minim using ex
  let b (j : ℕ) := familyMix T (q j) (V j)
  have fb (j i) : FiniteVec T (b j i) := finiteVec_familyMix T _ (fin j) i
  let m (j : ℕ) := familySq T w (b j)
  have hi : m 0 ≤ familySq T w f := by
    refine (familySq_mix_le T w hw (minim 0 (Nat.zero_le _)).1 (fin 0)).trans_eq ?_
    simp only [familySq, V, sqNorm_shift, (minim 0 (Nat.zero_le _)).1.const]
  obtain ⟨j,hj,drop⟩ := decreasing_step m hN (familySq_nonneg T w hw (b N)) (hi.trans size)
  have law := (minim j hj.le).1
  refine ⟨j,hj,q j,law,fun g hg => ?_⟩
  let moved (s : Posn k) (i : I) := shift T s (b j i)
  have near (s : Posn k) (cover : ∀ a ∈ S j, ∃ d ∈ S (j+1), act d = s * act a) :
      familyNorm T w (moved s - b (j+1)) ≤ e := by
    have lift (a : ↥(S j)) : ∃ d : ↥(S (j+1)), act d.val = s * act a.val := by
      obtain ⟨d,hd,v⟩ := cover a.val a.property
      exact ⟨⟨d,hd⟩,v⟩
    choose L hL using lift
    let p := Tree.transfer (q j) L
    have same : familyMix T p (V (j+1)) = moved s := by
      funext i x
      unfold familyMix mix p
      rw [Tree.transfer_wgt]
      apply wgt_congr
      intro a
      simp only [Function.comp_apply, V, hL, shift_mul]
      rfl
    have proj := (minim (j+1) hj).2 p (Tree.transfer_law law L)
    rw [same] at proj
    have eq : familySq T w (moved s) = m j :=
      wgt_congr _ (fun i => sqNorm_shift T s (b j i))
    rw [eq] at proj
    exact Real.sqrt_le_iff.mpr ⟨he.le, proj.trans (sub_le_iff_le_add'.mpr drop)⟩
  have n := near 1 (fun a ha => ⟨a,hs j hj ha, (one_mul _).symm⟩)
  rw [show moved 1 = b j from funext fun i => shift_one T (b j i),familyNorm_sub_comm] at n
  refine (familyNorm_triangle T w hw (f := moved g) (g := b (j+1)) (h := b j)
    (fun i => (fb j i).shift _) (fb _) (fb _)).trans ?_
  linarith only [n, near g (ht j hj g hg)]

#print axioms joint_stopping
end ConcreteF.TriEnergy
