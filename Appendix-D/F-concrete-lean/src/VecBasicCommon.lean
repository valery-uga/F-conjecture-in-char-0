import VecBasicProjection

/-!
# Simultaneous averaging with translations and normalizers

For each stage compare two finite hulls, minimizing separately in
each component. The support used for the common average is all products
of one possible multiplier per component. The sums of component minima
telescope with the inner hull at stage j equal to the outer hull at j+1.
The input lists are specified before a single minimum is computed.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Common

variable {k : Type*} [Field k] (T : Table k)
variable {I : Type*} [Fintype I]
variable {S P : Finset (Posn k)} (w : I → ℝ)
variable {f z : I → T.Point → ℝ} {q : ↥P → ℝ} {e : ℝ}

/-- The movement statement (1) of Note I for a pair of sufficiently
close weighted minima. The tests can differ in every component. -/
theorem control (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, FiniteVec T (f i))
    (size : familySq T w f ≤ 4) (hz : ∀ i, FiniteVec T (z i))
    (minim : ∀ i, Minimum T S (f i) (z i)) (hq : IsLaw q)
    (he : 0 < e) (he1 : e ≤ 1)
    (drop : familySq T w (fun i => avgShift T q Subtype.val (f i)) ≤ familySq T w z + e^2)
    (X Y : I → Finset (Posn k)) (inside : P ⊆ S)
    (tr : ∀ a ∈ P, ∀ i, ∀ x ∈ X i, x*a ∈ S)
    (nm : ∀ a ∈ P, ∀ i, ∀ y ∈ Y i, y*a*y⁻¹ ∈ S)
    (dg : ∃ d : I → ℝ, wgt w (fun i => (d i)^2) ≤ (e^2)^2 ∧
      ∀ i, ∀ y ∈ Y i, rootNorm T (shift T y (f i) - f i) ≤ d i) :
    (∃ r : I → ℝ, wgt w (fun i => (r i)^2) ≤ (2*e)^2 ∧
      ∀ i, ∀ x ∈ X i, rootNorm T (shift T x (avgShift T q Subtype.val (f i)) -
        avgShift T q Subtype.val (f i)) ≤ r i) ∧
    (∃ r : I → ℝ, wgt w (fun i => (r i)^2) ≤ (5*e)^2 ∧
      ∀ i, ∀ x ∈ Y i, rootNorm T (shift T x (avgShift T q Subtype.val (f i)) -
        avgShift T q Subtype.val (f i)) ≤ r i) := by
  let b := fun i => avgShift T q Subtype.val (f i)
  have hb : ∀ i, FiniteVec T (b i) := fun i => finiteVec_avgShift T _ _ (hf i)
  have mb : ∀ i, sqNorm T (b i-z i) ≤ sqNorm T (b i)-sqNorm T (z i) :=
    fun i => (minim i).project hq Subtype.val (fun a => inside a.property)
  have sb : familyNorm T w b ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    have bs : familySq T w b ≤ familySq T w f :=
      wgt_mono hw (fun i => sq_avg_le T hq _ (hf i))
    exact ⟨by norm_num,(bs.trans size).trans (by norm_num)⟩
  constructor
  · refine maxima T w hw b X ?_
    intro a ha
    let y := fun i => shift T (a i) (b i)
    have hy : ∀ i, FiniteVec T (y i) := fun i => (hb i).shift _
    have ok (i : I) (u : ↥P) : a i * u.val ∈ S := by
      rcases Finset.mem_insert.mp (ha i) with h|h
      · rw [h,one_mul]
        exact inside u.property
      exact tr _ u.property i _ h
    have my (i : I) : sqNorm T (y i-z i) ≤ sqNorm T (y i)-sqNorm T (z i) := by
      unfold y b
      rw [shift_avg]
      exact (minim i).project hq _ (ok i)
    have sy : familySq T w y = familySq T w b := wgt_congr _ (fun _ => sqNorm_shift T _ _)
    have same : familyNorm T w (y-y) ≤ 0 := by
      simp [sub_self, familyNorm, familySq, wgt, sqNorm_zero]
    have r := normal_cost T w hw hb hz hy hy he.le le_rfl sb mb my drop sy same
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.sqrt_sq he.le, ← two_mul] at r
    exact r
  · obtain ⟨d,bd,hd⟩ := dg
    refine maxima T w hw b Y ?_
    intro a ha
    let y := fun i => shift T (a i) (b i)
    let c := fun (i : I) (u : ↥P) => a i * u.val * (a i)⁻¹
    let x := fun i => avgShift T q (c i) (f i)
    have hx : ∀ i, FiniteVec T (x i) := fun i => finiteVec_avgShift T _ _ (hf i)
    have hy : ∀ i, FiniteVec T (y i) := fun i => (hb i).shift _
    have ok (i : I) (u : ↥P) : c i u ∈ S := by
      unfold c
      rcases Finset.mem_insert.mp (ha i) with h|h
      · rw [h,one_mul,inv_one,mul_one]
        exact inside u.property
      exact nm _ u.property i _ h
    have mx (i : I) : sqNorm T (x i-z i) ≤ sqNorm T (x i)-sqNorm T (z i) :=
      (minim i).project hq (c i) (ok i)
    have sy : familySq T w y = familySq T w b := wgt_congr _ (fun _ => sqNorm_shift T _ _)
    have near : familyNorm T w (y-x) ≤ e^2 := by
      refine norm_of_rates T w hw _ d (sq_nonneg _) bd (fun i => ?_)
      refine (conjugate_error T hq Subtype.val (hf i) (a i)).trans ?_
      rcases Finset.mem_insert.mp (ha i) with h|h
      · rw [h,shift_one,sub_self,rootNorm_zero]
        exact abs_nonneg _
      exact (hd i _ h).trans (le_abs_self _)
    exact (normal_cost T w hw hb hz hx hy he.le (sq_nonneg _) sb mb mx drop sy near).trans
      (normal_cost_small _ he he1)

/-- A decreasing sequence of supports works whenever each inner product
and all requested translates and conjugates belong to the preceding
support. The number of components only enters the support construction. -/
theorem common (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : I → T.Point → ℝ) (hf : ∀ i, FiniteVec T (f i))
    (size : familySq T w f ≤ 4)
    (S : ℕ → Finset (Posn k)) (X Y : ℕ → I → Finset (Posn k))
    {N : ℕ} {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hn : 4 ≤ (N:ℝ)*e^2)
    (one : ∀ j ≤ N, 1 ∈ S j)
    (comm : ∀ j ≤ N, ∀ a ∈ S j, ∀ b ∈ S j, Commute a b)
    (inside : ∀ j < N, productSet (S (j+1)) (Fintype.card I) ⊆ S j)
    (tr : ∀ j < N, ∀ a ∈ productSet (S (j+1)) (Fintype.card I), ∀ i, ∀ x ∈ X j i, x*a ∈ S j)
    (nm : ∀ j < N, ∀ a ∈ productSet (S (j+1)) (Fintype.card I), ∀ i, ∀ y ∈ Y j i, y*a*y⁻¹ ∈ S j)
    (dg : ∀ j < N, ∃ d : I → ℝ, wgt w (fun i => (d i)^2) ≤ (e^2)^2 ∧
      ∀ i, ∀ y ∈ Y j i, rootNorm T (shift T y (f i) - f i) ≤ d i) :
    ∃ j < N, ∃ q : ↥(productSet (S (j+1)) (Fintype.card I)) → ℝ, IsLaw q ∧
    (∃ r : I → ℝ, wgt w (fun i => (r i)^2) ≤ (2*e)^2 ∧
      ∀ i, ∀ x ∈ X j i, rootNorm T (shift T x (avgShift T q Subtype.val (f i)) -
        avgShift T q Subtype.val (f i)) ≤ r i) ∧
    (∃ r : I → ℝ, wgt w (fun i => (r i)^2) ≤ (5*e)^2 ∧
      ∀ i, ∀ x ∈ Y j i, rootNorm T (shift T x (avgShift T q Subtype.val (f i)) -
        avgShift T q Subtype.val (f i)) ≤ r i) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h; rw [h] at hn; norm_num at hn)
  have ex (j : ℕ) (i : I) : ∃ p : ↥(S j) → ℝ, j ≤ N →
      IsLaw p ∧ Minimum T (S j) (f i) (avgShift T p Subtype.val (f i)) := by
    by_cases h : j ≤ N
    · obtain ⟨p,hp⟩ := make_minimum T (one j h) (hf i)
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun hj => (h hj).elim⟩
  choose p hp using ex
  let z (j : ℕ) (i : I) := avgShift T (p j i) Subtype.val (f i)
  have hz (j i) : FiniteVec T (z j i) := finiteVec_avgShift T _ _ (hf i)
  let m := fun j => familySq T w (z j)
  have sz : m N ≤ familySq T w f :=
    wgt_mono hw (fun i => sq_avg_le T (hp N i le_rfl).1 _ (hf i))
  obtain ⟨j,hj,drop⟩ := increasing_step m hN (familySq_nonneg T w hw (z 0))
      (sz.trans (size.trans hn))
  have cm := simultaneous T (S (j+1)) (comm (j+1) hj) f hf (p (j+1))
    (fun i => (hp (j+1) i hj).1) Finset.univ
  rw [Finset.card_univ] at cm
  obtain ⟨q,hq,cmp⟩ := cm
  have small : familySq T w (fun i => avgShift T q Subtype.val (f i)) ≤ m (j+1) :=
    wgt_mono hw (fun i => cmp i (Finset.mem_univ i))
  exact ⟨j,hj,q,hq,control T w hw hf size (hz j) (fun i => (hp j i hj.le).2) hq
    he he1 (small.trans drop) (X j) (Y j) (inside _ hj) (tr _ hj) (nm _ hj) (dg _ hj)⟩

#print axioms common
end ConcreteF.TriEnergy.Common
