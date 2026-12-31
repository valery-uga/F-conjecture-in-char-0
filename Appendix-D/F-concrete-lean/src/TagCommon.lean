import TagHorizontal

/-! A single stage for both sides, allowing different averages. -/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Common

variable {k : Type*} [Field k] (T : Table k)
variable {I : Type*} [Fintype I]
theorem common_pair (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : Fin 2 → I → T.Point → ℝ) (hf : ∀ l i, FiniteVec T (f l i))
    (size : ∀ l, familySq T w (f l) ≤ 4)
    (S : ℕ → Finset (Posn k)) (X Y : Fin 2 → ℕ → I → Finset (Posn k))
    {N : ℕ} {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hn : 8 ≤ (N:ℝ)*e^2)
    (one : ∀ j ≤ N, 1 ∈ S j)
    (comm : ∀ j ≤ N, ∀ a ∈ S j, ∀ b ∈ S j, Commute a b)
    (inside : ∀ j < N, productSet (S (j+1)) (Fintype.card I) ⊆ S j)
    (tr : ∀ l, ∀ j < N, ∀ a ∈ productSet (S (j+1)) (Fintype.card I), ∀ i, ∀ x ∈ X l j i, x*a ∈ S j)
    (nm : ∀ l, ∀ j < N, ∀ a ∈ productSet (S (j+1)) (Fintype.card I), ∀ i, ∀ y ∈ Y l j i, y*a*y⁻¹ ∈ S j)
    (dg : ∀ l, ∀ j < N, ∃ d : I → ℝ, wgt w (fun i => (d i)^2) ≤ (e^2)^2 ∧
      ∀ i, ∀ y ∈ Y l j i, rootNorm T (shift T y (f l i) - f l i) ≤ d i) :
    ∃ j < N, ∀ l, ∃ q : ↥(productSet (S (j+1)) (Fintype.card I)) → ℝ, IsLaw q ∧
    (∃ r : I → ℝ, wgt w (fun i => (r i)^2) ≤ (2*e)^2 ∧
      ∀ i, ∀ x ∈ X l j i, rootNorm T (shift T x (avgShift T q Subtype.val (f l i)) -
        avgShift T q Subtype.val (f l i)) ≤ r i) ∧
    (∃ r : I → ℝ, wgt w (fun i => (r i)^2) ≤ (5*e)^2 ∧
      ∀ i, ∀ x ∈ Y l j i, rootNorm T (shift T x (avgShift T q Subtype.val (f l i)) -
        avgShift T q Subtype.val (f l i)) ≤ r i) := by

  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h; rw [h] at hn; norm_num at hn)
  have ex (l : Fin 2) (j : ℕ) (i : I) : ∃ p : ↥(S j) → ℝ, j ≤ N →
      IsLaw p ∧ Minimum T (S j) (f l i) (avgShift T p Subtype.val (f l i)) := by
    by_cases h : j ≤ N
    · obtain ⟨p,hp⟩ := make_minimum T (one j h) (hf l i)
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun hj => (h hj).elim⟩
  choose p hp using ex
  let z (l : Fin 2) (j : ℕ) (i : I) := avgShift T (p l j i) Subtype.val (f l i)
  have hz (l j i) : FiniteVec T (z l j i) := finiteVec_avgShift T _ _ (hf l i)
  let m := fun l j => familySq T w (z l j)
  have sz (l) : m l N ≤ 4 :=
    (wgt_mono hw (fun i => sq_avg_le T (hp l N i le_rfl).1 _ (hf l i))).trans (size l)
  obtain ⟨j,hj,drop⟩ := increasing_step (b := e^2) (fun j => m 0 j + m 1 j) hN
    (add_nonneg (familySq_nonneg T w hw (z 0 0)) (familySq_nonneg T w hw (z 1 0)))
    ((add_le_add (sz 0) (sz 1)).trans (by linarith only [hn]))
  have up (l : Fin 2) : m l j ≤ m l (j+1) := by
    have cm := simultaneous T (S (j+1)) (comm (j+1) hj) (f l) (hf l) (p l (j+1))
      (fun i => (hp l (j+1) i hj).1) Finset.univ
    rw [Finset.card_univ] at cm
    obtain ⟨q,hq,cmp⟩ := cm
    apply wgt_mono hw
    intro i
    have h := (hp l j i hj.le).2.project hq Subtype.val (fun a => inside j hj a.property)
    exact (sub_nonneg.mp ((sqNorm_nn T _).trans h)).trans (cmp i (Finset.mem_univ i))
  have step (l : Fin 2) : m l (j+1) ≤ m l j + e^2 := by
    fin_cases l
    · exact show m 0 (j+1) ≤ m 0 j + e^2 by linarith only [drop,up 1]
    exact show m 1 (j+1) ≤ m 1 j + e^2 by linarith only [drop,up 0]
  refine ⟨j,hj,?_⟩
  intro l
  have cm := simultaneous T (S (j+1)) (comm (j+1) hj) (f l) (hf l) (p l (j+1))
    (fun i => (hp l (j+1) i hj).1) Finset.univ
  rw [Finset.card_univ] at cm
  obtain ⟨q,hq,cmp⟩ := cm
  have small : familySq T w (fun i => avgShift T q Subtype.val (f l i)) ≤ m l (j+1) :=
    wgt_mono hw (fun i => cmp i (Finset.mem_univ i))
  exact ⟨q,hq,control T w hw (hf l) (size l) (hz l j) (fun i => (hp l j i hj.le).2) hq
    he he1 (small.trans (step l)) (X l j) (Y l j) (inside _ hj) (tr l _ hj) (nm l _ hj) (dg l _ hj)⟩

#print axioms common_pair
end ConcreteF.TriEnergy.Common
