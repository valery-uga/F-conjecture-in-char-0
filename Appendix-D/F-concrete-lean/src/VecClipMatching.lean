import VecBasicCommon
import VecClipFamily

/-!
# Separate laws selected at a common stage

The finite hulls may differ from one place to another. This is the
variant of the common projection argument needed when two existing
families are joined. Only one scalar sum of minima is compared between
neighboring stages.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Matching
open Common

variable {k : Type*} [Field k] (T : Table k)
variable {I : Type*} [Fintype I]
variable {S P : I → Finset (Posn k)} (w : I → ℝ)
variable {f z : I → T.Point → ℝ} {q : ∀ i, ↥(P i) → ℝ} {e : ℝ}

/-- The movement statement (1) of Note I for a pair of sufficiently
close weighted minima. The tests can differ in every component. -/
theorem separate_control (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, FiniteVec T (f i))
    (size : familySq T w f ≤ 4) (hz : ∀ i, FiniteVec T (z i))
    (minim : ∀ i, Minimum T (S i) (f i) (z i)) (hq : ∀ i, IsLaw (q i))
    (he : 0 < e) (he1 : e ≤ 1)
    (drop : familySq T w (fun i => avgShift T (q i) Subtype.val (f i)) ≤ familySq T w z + e^2)
    (X Y : I → Finset (Posn k)) (inside : ∀ i, P i ⊆ S i)
    (tr : ∀ i, ∀ a ∈ P i, ∀ x ∈ X i, x*a ∈ S i)
    (nm : ∀ i, ∀ a ∈ P i, ∀ y ∈ Y i, y*a*y⁻¹ ∈ S i)
    (dg : ∃ d : I → ℝ, wgt w (fun i => (d i)^2) ≤ (e^2)^2 ∧
      ∀ i, ∀ y ∈ Y i, rootNorm T (shift T y (f i) - f i) ≤ d i) :
    (∃ r : I → ℝ, wgt w (fun i => (r i)^2) ≤ (2*e)^2 ∧
      ∀ i, ∀ x ∈ X i, rootNorm T (shift T x (avgShift T (q i) Subtype.val (f i)) -
        avgShift T (q i) Subtype.val (f i)) ≤ r i) ∧
    (∃ r : I → ℝ, wgt w (fun i => (r i)^2) ≤ (5*e)^2 ∧
      ∀ i, ∀ x ∈ Y i, rootNorm T (shift T x (avgShift T (q i) Subtype.val (f i)) -
        avgShift T (q i) Subtype.val (f i)) ≤ r i) := by
  let b := fun i => avgShift T (q i) Subtype.val (f i)
  have hb : ∀ i, FiniteVec T (b i) := fun i => finiteVec_avgShift T _ _ (hf i)
  have mb : ∀ i, sqNorm T (b i-z i) ≤ sqNorm T (b i)-sqNorm T (z i) :=
    fun i => (minim i).project (hq i) Subtype.val (fun a => inside i a.property)
  have sb : familyNorm T w b ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    have bs : familySq T w b ≤ familySq T w f :=
      wgt_mono hw (fun i => sq_avg_le T (hq i) _ (hf i))
    exact ⟨by norm_num,(bs.trans size).trans (by norm_num)⟩
  constructor
  · refine maxima T w hw b X ?_
    intro a ha
    let y := fun i => shift T (a i) (b i)
    have hy : ∀ i, FiniteVec T (y i) := fun i => (hb i).shift _
    have ok (i : I) (u : ↥(P i)) : a i * u.val ∈ S i := by
      rcases Finset.mem_insert.mp (ha i) with h|h
      · rw [h,one_mul]
        exact inside i u.property
      exact tr i _ u.property _ h
    have my (i : I) : sqNorm T (y i-z i) ≤ sqNorm T (y i)-sqNorm T (z i) := by
      unfold y b
      rw [shift_avg]
      exact (minim i).project (hq i) _ (ok i)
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
    let c := fun (i : I) (u : ↥(P i)) => a i * u.val * (a i)⁻¹
    let x := fun i => avgShift T (q i) (c i) (f i)
    have hx : ∀ i, FiniteVec T (x i) := fun i => finiteVec_avgShift T _ _ (hf i)
    have hy : ∀ i, FiniteVec T (y i) := fun i => (hb i).shift _
    have ok (i : I) (u : ↥(P i)) : c i u ∈ S i := by
      unfold c
      rcases Finset.mem_insert.mp (ha i) with h|h
      · rw [h,one_mul,inv_one,mul_one]
        exact inside i u.property
      exact nm i _ u.property _ h
    have mx (i : I) : sqNorm T (x i-z i) ≤ sqNorm T (x i)-sqNorm T (z i) :=
      (minim i).project (hq i) (c i) (ok i)
    have sy : familySq T w y = familySq T w b := wgt_congr _ (fun _ => sqNorm_shift T _ _)
    have near : familyNorm T w (y-x) ≤ e^2 := by
      refine norm_of_rates T w hw _ d (sq_nonneg _) bd (fun i => ?_)
      refine (conjugate_error T (hq i) Subtype.val (hf i) (a i)).trans ?_
      rcases Finset.mem_insert.mp (ha i) with h|h
      · rw [h,shift_one,sub_self,rootNorm_zero]
        exact abs_nonneg _
      exact (hd i _ h).trans (le_abs_self _)
    exact (normal_cost T w hw hb hz hx hy he.le (sq_nonneg _) sb mb mx drop sy near).trans
      (normal_cost_small _ he he1)

/-- The family of minima now has a different support at each place.
No convolution or commutation assumption is required. -/
theorem separate_average (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : I → T.Point → ℝ) (hf : ∀ i, FiniteVec T (f i))
    (size : familySq T w f ≤ 4)
    (S X Y : ℕ → I → Finset (Posn k))
    {N : ℕ} {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hn : 4 ≤ (N:ℝ)*e^2)
    (one : ∀ j ≤ N, ∀ i, 1 ∈ S j i)
    (inside : ∀ j < N, ∀ i, S (j+1) i ⊆ S j i)
    (tr : ∀ j < N, ∀ i, ∀ a ∈ S (j+1) i, ∀ x ∈ X j i, x*a ∈ S j i)
    (nm : ∀ j < N, ∀ i, ∀ a ∈ S (j+1) i, ∀ y ∈ Y j i, y*a*y⁻¹ ∈ S j i)
    (dg : ∀ j < N, ∃ d : I → ℝ, wgt w (fun i => (d i)^2) ≤ (e^2)^2 ∧
      ∀ i, ∀ y ∈ Y j i, rootNorm T (shift T y (f i) - f i) ≤ d i) :
    ∃ j < N, ∃ q : ∀ i, ↥(S (j+1) i) → ℝ, (∀ i, IsLaw (q i)) ∧
    (∃ r : I → ℝ, wgt w (fun i => (r i)^2) ≤ (2*e)^2 ∧
      ∀ i, ∀ x ∈ X j i, rootNorm T (shift T x (avgShift T (q i) Subtype.val (f i)) -
        avgShift T (q i) Subtype.val (f i)) ≤ r i) ∧
    (∃ r : I → ℝ, wgt w (fun i => (r i)^2) ≤ (5*e)^2 ∧
      ∀ i, ∀ x ∈ Y j i, rootNorm T (shift T x (avgShift T (q i) Subtype.val (f i)) -
        avgShift T (q i) Subtype.val (f i)) ≤ r i) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h; rw [h] at hn; norm_num at hn)
  have ex (j : ℕ) (i : I) : ∃ p : ↥(S j i) → ℝ, j ≤ N →
      IsLaw p ∧ Minimum T (S j i) (f i) (avgShift T p Subtype.val (f i)) := by
    by_cases h : j ≤ N
    · obtain ⟨p,hp⟩ := make_minimum T (one j h i) (hf i)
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
  have law (i) : IsLaw (p (j+1) i) := (hp _ i hj).1
  exact ⟨j,hj,p (j+1),law,separate_control T w hw hf size (hz j)
    (fun i => (hp j i hj.le).2) law he he1 drop (X j) (Y j)
    (inside j hj) (tr j hj) (nm j hj) (dg j hj)⟩

#print axioms separate_control
#print axioms separate_average
end ConcreteF.TriEnergy.Matching
