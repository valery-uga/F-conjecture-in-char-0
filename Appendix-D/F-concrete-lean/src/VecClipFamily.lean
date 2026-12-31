import VecClipDisjoint

/-!
# Simultaneous clipping and contraction on the table

These bounds retain the sum of squared norms and the sum of squared
individual movement tolerances. Thus applying the vector estimates
at different places entails no factor for the number of places.
-/
open scoped Classical
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {J : Type*} [Fintype J] {a b w : J → ℝ} {u v : ℝ}

theorem clip_weighted_cs (hw : ∀ j, 0 ≤ w j) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : wgt w (fun j => a j ^ 2) ≤ u^2)
    (hb : wgt w (fun j => b j ^ 2) ≤ v^2) :
    wgt w (fun j => a j * b j) ≤ u*v := by
  have p (t : ℝ) :
      0 ≤ wgt w (fun j => a j ^ 2) + t^2 * wgt w (fun j => b j ^ 2) -
        2 * (t * wgt w (fun j => a j * b j)) := by
    refine (wgt_nn hw (f := fun j => (a j - t*b j)^2) (fun j => sq_nonneg _)).trans_eq ?_
    simp only [wgt,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have h := quadCS (wgt_nn hw (fun _ => sq_nonneg _)) (wgt_nn hw (fun _ => sq_nonneg _)) p
  exact ((le_abs_self _).trans h).trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hu,ha⟩)
    (Real.sqrt_le_iff.mpr ⟨hv,hb⟩) (Real.sqrt_nonneg _) hu)

theorem clip_sum_cs (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : ∑ j, a j ^ 2 ≤ u^2) (hb : ∑ j, b j ^ 2 ≤ v^2) :
    ∑ j, a j * b j ≤ u*v := by
  have hw (j : J) : 0 ≤ (1:ℝ) := zero_le_one
  have a' : wgt (fun _ : J => 1) (fun j => a j ^ 2) ≤ u^2 := by simpa [wgt] using ha
  have b' : wgt (fun _ : J => 1) (fun j => b j ^ 2) ≤ v^2 := by simpa [wgt] using hb
  simpa [wgt] using clip_weighted_cs hw hu hv a' b'

theorem clip_weighted_two (hw : ∀ j, 0 ≤ w j) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : wgt w (fun j => a j ^ 2) ≤ u^2)
    (hb : wgt w (fun j => b j ^ 2) ≤ v^2) :
    wgt w (fun j => (2*a j + b j)^2) ≤ (2*u+v)^2 := by
  have eq : wgt w (fun j => (2*a j + b j)^2) =
      4*wgt w (fun j => a j ^2) + 4*wgt w (fun j => a j*b j) +
        wgt w (fun j => b j ^2) := by
    simp only [wgt,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [eq]
  linarith only [ha,hb,clip_weighted_cs hw hu hv ha hb]

variable {k : Type*} [Field k] (T : Table k) {f g : J → T.Point → ℝ}

/-- The estimates can be supplied for arbitrary pointwise upper bounds a,b.
In particular these can be the maxima over different test lists. -/
theorem shift_contraction_family (hw : ∀ j, 0 ≤ w j) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : ∀ j, FiniteVec T (f j)) (x y z : J → Posn k)
    (rel : ∀ j, x j*y j = z j*x j)
    (dx : ∀ j, rootNorm T (shift T (x j) (f j)-f j) ≤ a j)
    (dz : ∀ j, rootNorm T (shift T (z j) (f j)-f j) ≤ b j)
    (ha : wgt w (fun j => a j ^ 2) ≤ u^2)
    (hb : wgt w (fun j => b j ^ 2) ≤ v^2) :
    familySq T w (fun j => shift T (y j) (f j) - f j) ≤ (2*u+v)^2 := by
  apply le_trans _ (clip_weighted_two hw hu hv ha hb)
  apply wgt_mono hw
  intro j
  rw [← rootNorm_sq]
  exact pow_le_pow_left₀ (rootNorm_nn T _)
    ((shift_contraction T (hf j) (rel j)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (dx j) (by norm_num : (0:ℝ) ≤ 2)) (dz j))) _

theorem shift_contraction_weighted (hw : ∀ j, 0 ≤ w j) (hu : 0 ≤ u)
    (hf : ∀ j, FiniteVec T (f j)) (x y z : J → Posn k)
    (rel : ∀ j, x j*y j = z j*x j)
    (dx : ∀ j, rootNorm T (shift T (x j) (f j)-f j) ≤ a j)
    (dz : ∀ j, rootNorm T (shift T (z j) (f j)-f j) ≤ b j)
    (ha : wgt w (fun j => a j ^ 2) ≤ (5*u)^2)
    (hb : wgt w (fun j => b j ^ 2) ≤ (5*u)^2) :
    familySq T w (fun j => shift T (y j) (f j) - f j) ≤ (15*u)^2 := by
  simpa only [show 2*(5*u)+5*u=15*u by ring] using
    shift_contraction_family T hw (u := 5*u) (v := 5*u) (by positivity) (by positivity)
      hf x y z rel dx dz ha hb

/-- Note I §7, summing bad masses with multiplicity across places.
The law, parameter set and translations may vary independently by place. -/
theorem clip_joint {A : J → Type*} [∀ j, Fintype (A j)] {q : ∀ j, A j → ℝ}
    (hq : ∀ j, IsLaw (q j)) (s : ∀ j, A j → Posn k)
    (hf : ∀ j, FiniteVec T (f j)) (hg : ∀ j, FiniteVec T (g j))
    (nf : ∀ j, 0 ≤ f j) (ng : ∀ j, 0 ≤ g j)
    (bf : ∑ j, sqNorm T (f j) ≤ 1) (bg : ∑ j, sqNorm T (g j) ≤ 1)
    {τ L : ℝ} (ht : 0 < τ) (hL : 0 < L) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (dg : ∀ j i, rootNorm T (shift T (s j i) (g j)-g j) ≤ a j)
    (db : ∀ j i, rootNorm T (shift T (s j i) (avgShift T (q j) (s j) (f j))-
      avgShift T (q j) (s j) (f j)) ≤ b j)
    (ha : ∑ j, a j ^ 2 ≤ u^2) (hb : ∑ j, b j ^ 2 ≤ v^2) :
    (∑ j, mass T.wt (clipEvent T (f j) (g j) (avgShift T (q j) (s j) (f j)) τ L)) ≤
      2/τ^2 * (L⁻¹ + u + L*v) := by
  have p : ∑ j, rootNorm T (f j)^2 ≤ (1:ℝ)^2 := by simpa only [rootNorm_sq,one_pow] using bf
  have A1 := clip_sum_cs zero_le_one hu p ha
  have B1 := clip_sum_cs zero_le_one hv p hb
  simp only [one_mul] at A1 B1
  have each (j : J) := clip_bound_general T (hq j) (s j) (hf j) (hg j) (nf j) (ng j)
    ht hL (dg j) (db j)
  apply (Finset.sum_le_sum (fun j _ => each j)).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [mul_add,mul_left_comm (rootNorm T _) L,Finset.sum_add_distrib,← Finset.mul_sum]
  have h := mul_le_of_le_one_right (show 0 ≤ L⁻¹ by positivity) bg
  linarith only [A1,h,mul_le_mul_of_nonneg_left B1 hL.le]

#print axioms clip_weighted_cs
#print axioms shift_contraction_weighted
#print axioms clip_joint
end ConcreteF.TriEnergy
