import TagMulPool

/-! Placewise averaging of a commuting multiplicative action, retaining a commuting list. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (Places)
noncomputable section
namespace ConcreteF.JointWindow
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500

variable {T : Table Ground} {D : Groundˣ → Posn Ground} {v τ e u r L : ℝ} {d N : ℕ}
    {I : Type} [Fintype I] {S : I → Places} {f g : I → T.Point → ℝ}
    {Y : I → Finset (Posn Ground)}

theorem join_mul (unit : D 1 = 1) (mul : ∀ a b, D (a*b) = D a * D b) (top : v ≤ 1)
    (hv : 0 < v) (he : 0 < e) (he1 : e ≤ 1) (hn : 4 ≤ (N:ℝ)*e^2)
    (hf : Family T f Y u) (hg : Family T g
      (fun i => Signed.extMul D (S i) v (cost d N)) r)
    (hu : 0 ≤ u) (us : u ≤ e^2) (hr : 0 ≤ r) (ht : 0 < τ) (hL : 0 < L)
    (comm : ∀ i, ∀ y ∈ Y i, ∀ a, Commute y (D a)) :
    ∃ b : I → T.Point → ℝ, Matching.Joined T f g b
      (fun i => Signed.extMul D (S i) (inner v (2*N)) d)
      Y τ L e (2/τ^2*(L⁻¹+r+L*(2*e))) := by
  let A := fun j i => multPool (S i) v d N (N-j) D
  have step (j : ℕ) (hj : j < N) (i) (a) (ha : a ∈ A (j+1) i)
      (x) (hx : x ∈ A (j+1) i) : x*a ∈ A j i := by
    unfold A
    rw [show N-j = N-(j+1)+1 by omega]
    exact mult_step mul hv top (by omega) hx ha
  have one (j : ℕ) (i) : 1 ∈ A j i := mult_one unit hv _ _ _ _
  have inside (j : ℕ) (hj : j < N) (i) : A (j+1) i ⊆ A j i := by
    intro a ha
    simpa only [one_mul] using step j hj i a ha _ (one _ _)
  have nm (j : ℕ) (hj : j < N) (i) (a) (ha : a ∈ A (j+1) i)
      (y) (hy : y ∈ Y i) : y*a*y⁻¹ ∈ A j i := by
    obtain ⟨z,_,_,rfl⟩ := Signed.extMul_mem.mp ha
    rw [(comm i y hy z).eq,mul_inv_cancel_right]
    exact inside j hj i ha
  have fit (j : ℕ) (_ : j < N) (i) : A (j+1) i ⊆
      Signed.extMul D (S i) v (cost d N) := by
    intro a ha
    obtain ⟨z,m,w,rfl⟩ := Signed.extMul_mem.mp ha
    refine Signed.extMul_mem.mpr ⟨z,opSet_mono _ ?_ m,?_,rfl⟩
    · unfold cost; omega
    exact fun t ht => (w t ht).trans ((span_hi hv (by omega : 2*(N-(j+1)) ≤ 2*N)).trans (by linarith))
  obtain ⟨j,hj,q,hq,both⟩ := Matching.join_layers T A (fun j => A (j+1)) (fun _ => Y)
    he he1 hn (fun _ _ => one _) inside step nm (fun _ _ _ => Finset.Subset.refl _)
    fit (fun _ _ _ => Finset.Subset.refl _) hf hg hu us hr ht hL
  exact ⟨_,Positive.Family.relax T both.trans (by positivity) le_rfl
    (fun _ => mult_small hv _ _ _ _ _),both.normals,both.covered⟩

#print axioms join_mul
end ConcreteF.JointWindow
