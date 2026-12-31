import VecTreeProducts

/-!
# Removing the radial shifts and signs

All bounds in this file are deterministic. After fixing the levels
of three draws, the only extra operators on an active coordinate are
powers of the radial generator and possibly a sign. Their movement
is estimated on the averaged coordinate, one place at a time.
-/
open scoped Classical BigOperators
open ConcreteF.Final
open ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k G A S I : Type*} [Field k] [CommGroup G] [Fintype A] [Fintype S] [Fintype I]
    {T : Table k} {q : S → A → ℝ} {x : S → A → G} {f : T.Point → ℝ}

omit [Fintype S] in
theorem product_contract (D : G →* Posn k) (pq : ∀ v, IsLaw (q v)) (x : S → A → G)
    (hf : FiniteVec T f) (L : Finset S) :
    rootNorm T (applyOp T D (∏ v ∈ L, Spectral.R (q v) (x v)) f) ≤ rootNorm T f := by
  induction L using Finset.induction_on with
  | empty => rw [Finset.prod_empty,apply_one]
  | @insert v s h ih =>
    rw [Finset.prod_insert h,apply_mul]
    exact (rootNorm_R T D (pq v) _ (apply_finite _ _ _ hf)).trans ih

theorem after_extra (D : G →* Posn k) (pq : ∀ v, IsLaw (q v))
    (hf : FiniteVec T f) {L : Finset S} {v : S} (hv : v ∉ L)
    (u : G) :
    rootNorm T (shift T (D u) (applyOp T D (K q x L) f) - applyOp T D (K q x L) f) ≤
      rootNorm T (shift T (D u) (applyOp T D (Spectral.R (q v) (x v)) f) -
        applyOp T D (Spectral.R (q v) (x v)) f) := by
  let U := Finset.univ \ L
  have hit : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩
  let M := ∏ j ∈ U.erase v, Spectral.R (q j) (x j)
  have eq : K q x L = M * Spectral.R (q v) (x v) :=
    (Finset.prod_erase_mul U _ hit).symm
  rw [eq,apply_mul,← apply_shift,← map_sub]
  have hR := apply_finite T D (Spectral.R (q v) (x v)) hf
  exact product_contract D pq x ((hR.shift _).sub hR) (U.erase v)

omit [Fintype S] in
theorem accumulate (D : G →* Posn k) (u : S → G) (hf : FiniteVec T f)
    {δ : ℝ} (U : Finset S) (ok : ∀ v ∈ U, rootNorm T (shift T (D (u v)) f - f) ≤ δ) :
    rootNorm T (applyOp T D (∏ v ∈ U, atom (u v)) f - f) ≤ U.card * δ := by
  induction U using Finset.induction_on with
  | empty => simp [rootNorm_zero]
  | @insert v s hv ih =>
    rw [Finset.prod_insert hv,apply_mul,apply_atom,Finset.card_insert_of_notMem hv,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    let B := ∏ j ∈ s, atom (u j)
    have hB := apply_finite T D B hf
    refine (rootNorm_triangle T (hB.shift (D (u v))) (hf.shift (D (u v))) hf).trans ?_
    rw [rootNorm_shift_sub]
    exact add_le_add (ih (fun j jh => ok j (Finset.mem_insert_of_mem jh)))
      (ok v (Finset.mem_insert_self _ _))

theorem offset_compare (D : G →* Posn k) (pq : ∀ v, IsLaw (q v))
    (hf : FiniteVec T f) (size : rootNorm T f ≤ 1)
    (L : Finset S) (u : S → G) {δ : ℝ} (hd : 0 ≤ δ)
    (ok : ∀ v ∉ L, rootNorm T (shift T (D (u v)) (applyOp T D (Spectral.R (q v) (x v)) f) -
        applyOp T D (Spectral.R (q v) (x v)) f) ≤ δ) :
    |pair T (applyOp T D ((∏ v ∈ Finset.univ \ L, atom (u v)) * K q x L) f) f -
      pair T (applyOp T D (K q x L) f) f| ≤ Fintype.card S * δ := by
  let U := Finset.univ \ L
  let B := ∏ v ∈ U, atom (u v)
  have kf := apply_finite T D (K q x L) hf
  have g := apply_finite T D B kf
  rw [apply_mul, ← pair_sub_left T g kf f]
  refine (pair_le T (g.sub kf) hf).trans ((mul_le_of_le_one_right (rootNorm_nn _ _) size).trans ?_)
  have b (v : S) (hv : v ∈ U) :=
    (after_extra (x := x) D pq hf (Finset.mem_sdiff.mp hv).2 (u v)).trans
      (ok v (Finset.mem_sdiff.mp hv).2)
  exact (accumulate D u kf U b).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ U)) hd)

theorem single_operator_mean (T : Table k) (D : G →* Posn k)
    {q : S → A → ℝ} (pq : ∀ v, IsLaw (q v)) (x : S → A → G)
    (L : Finset S) (s : S → Fin 3) (u : S → G)
    {f : T.Point → ℝ} (hf : FiniteVec T f) :
    av (prodLaw q) (prodLaw q) (prodLaw q) (fun a b c =>
      pair T (shift T (D (ratioMany x L s u a b c)) f) f) =
      pair T (applyOp T D ((∏ v ∈ Finset.univ \ L, atom (u v)) * K q x L) f) f := by
  rw [← opAvg_ratioMany pq x L s u]
  simp only [opAvg_apply_pair T D _ _ hf, apply_atom,av]

theorem weighted_error {p : I → ℝ} (hp : IsLaw p)
    {F Q : I → ℝ} {δ : ℝ} (h : ∀ i, |F i - Q i| ≤ δ) :
    |wgt p F - wgt p Q| ≤ δ := by
  rw [← wgt_sub]
  exact (abs_wgt hp _).trans (hp.le h)

theorem many_operator_mean {D : I → G →* Posn k} {w : I → ℝ} (hw : IsLaw w)
    {q : S → A → ℝ} (pq : ∀ v, IsLaw (q v)) (x : S → A → G)
    (L : Finset S) (s : S → Fin 3) (u : S → G)
    {b : Vectors T I} (hb : ∀ i, FiniteVec T (b i))
    (size : ∀ i, rootNorm T (b i) ≤ 1) {δ : ℝ} (hd : 0 ≤ δ)
    (ok : ∀ i, ∀ v ∉ L,
      rootNorm T (shift T (D i (u v)) (applyOp T (D i) (Spectral.R (q v) (x v)) (b i)) -
        applyOp T (D i) (Spectral.R (q v) (x v)) (b i)) ≤ δ) :
    |av (prodLaw q) (prodLaw q) (prodLaw q) (fun a y c =>
      corr T D w b (ratioMany x L s u a y c)) -
       wgt w (fun i => pair T (applyOp T (D i) (K q x L) (b i)) (b i))| ≤ Fintype.card S * δ := by
  let ψ := fun i a y c => pair T (shift T (D i (ratioMany x L s u a y c)) (b i)) (b i)
  rw [show av (prodLaw q) (prodLaw q) (prodLaw q) (fun a y c =>
      corr T D w b (ratioMany x L s u a y c)) =
      wgt w (fun i => av (prodLaw q) (prodLaw q) (prodLaw q) (ψ i)) from
    (av_fubini w _ _ _ ψ).symm]
  apply weighted_error hw
  intro i
  unfold ψ
  rw [single_operator_mean T _ pq x L s u (hb i)]
  exact offset_compare (D i) pq (hb i) (size i) L u hd (ok i)

#print axioms offset_compare
#print axioms many_operator_mean
end ConcreteF.TriEnergy.Tree
