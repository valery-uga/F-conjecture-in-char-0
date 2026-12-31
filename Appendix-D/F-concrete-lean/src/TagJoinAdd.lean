import TagSquareAdd

/-! Placewise averaging of a second additive action, retaining a commuting list. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (Places)
noncomputable section
namespace ConcreteF.JointWindow
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500

variable {T : Table Ground} {h : RatFunc Ground} {v τ e u r L : ℝ} {d N : ℕ}
    {I : Type} [Fintype I] {S : I → Places} {f g : I → T.Point → ℝ}
    {Y : I → Finset (Posn Ground)}

theorem join_add (hv : 0 < v) (he : 0 < e) (he1 : e ≤ 1) (hn : 4 ≤ (N:ℝ)*e^2)
    (hf : Family T f Y u) (hg : Family T g
      (fun i => (Signed.addWin (S i) v (cost d N)).image (Row.motion h)) r)
    (hu : 0 ≤ u) (us : u ≤ e^2) (hr : 0 ≤ r) (ht : 0 < τ) (hL : 0 < L)
    (comm : ∀ i, ∀ y ∈ Y i, ∀ a, Commute y (Row.motion h a)) :
    ∃ b : I → T.Point → ℝ, Matching.Joined T f g b
      (fun i => (Signed.addWin (S i) (inner v N) d).image (Row.motion h))
      Y τ L e (2/τ^2*(L⁻¹+r+L*(2*e))) := by
  let A := fun j i => pool (S i) v d N (N-j) (Row.motion h)
  have p := point_pair 0 h
  have step (j : ℕ) (hj : j < N) (i) (a) (ha : a ∈ A (j+1) i)
      (x) (hx : x ∈ A (j+1) i) : x*a ∈ A j i := by
    unfold A
    rw [show N-j = N-(j+1)+1 by omega]
    exact pool_add p hx ha
  have one (j : ℕ) (i) : 1 ∈ A j i := pool_one p hv _ _ _ _
  have inside (j : ℕ) (hj : j < N) (i) : A (j+1) i ⊆ A j i := by
    intro a ha
    simpa only [one_mul] using step j hj i a ha _ (one _ _)
  have nm (j : ℕ) (hj : j < N) (i) (a) (ha : a ∈ A (j+1) i)
      (y) (hy : y ∈ Y i) : y*a*y⁻¹ ∈ A j i := by
    obtain ⟨z,_,_,rfl⟩ := atPool.mp ha
    rw [(comm i y hy z).eq,mul_inv_cancel_right]
    exact inside j hj i ha
  have fit (j : ℕ) (_ : j < N) (i) : A (j+1) i ⊆
      (Signed.addWin (S i) v (cost d N)).image (Row.motion h) := by
    intro a ha
    obtain ⟨z,m,w,rfl⟩ := atPool.mp ha
    refine Finset.mem_image.mpr ⟨z,Signed.mem_addWin.mpr ⟨opSet_mono _ ?_ m,?_⟩,rfl⟩
    · unfold cost; omega
    exact fun t ht => (w t ht).trans ((span_hi hv (Nat.sub_le N (j+1))).trans (by linarith))
  obtain ⟨j,hj,q,hq,both⟩ := Matching.join_layers T A (fun j => A (j+1)) (fun _ => Y)
    he he1 hn (fun _ _ => one _) inside step nm (fun _ _ _ => Finset.Subset.refl _)
    fit (fun _ _ _ => Finset.Subset.refl _) hf hg hu us hr ht hL
  exact ⟨_,Positive.Family.relax T both.trans (by positivity) le_rfl
    (fun _ => small_test hv _ _),both.normals,both.covered⟩

#print axioms join_add
end ConcreteF.JointWindow
