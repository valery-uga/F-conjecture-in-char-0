import GroupLayer

/-! A geometric sequence of radii for joins by a normal subgroup.
Each conjugation may enlarge coefficients by a factor of 100. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open ConcreteF.TriEnergy.Signed (workError workPrecision clipSize stages)
open ConcreteF.TriEnergy.Residual.FixedField (sites million)
open ConcreteF.Windows
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.JointWindow
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {I : Type} [Fintype I] {d r j N : ℕ}
variable {f g : I → T.Point → ℝ} {Y : I → Finset (Posn Ground)} {τ L e u v : ℝ}

theorem Layers.join (a : Layers I Y d) (hr : 0 < r)
    (he : 0 < e) (he1 : e ≤ 1) (hn : 4 ≤ (N:ℝ)*e^2)
    (hf : Family T f Y u)
    (hg : Family T g (fun i => a.sets i (d+16*N) (r:ℝ)⁻¹) v)
    (hu : 0 ≤ u) (us : u ≤ e^2) (hv : 0 ≤ v) (ht : 0 < τ) (hL : 0 < L) :
    ∃ z : I → T.Point → ℝ, Matching.Joined T f g z
      (fun i => a.sets i d (rad r N)) Y τ L e (2/τ^2*(L⁻¹+v+L*(2*e))) := by
  let S := fun j i => a.sets i (d+16*(N-j)) (rad r j)
  have one (j i) : 1 ∈ S j i := a.one _ _ _ (rad_pos hr j)
  have inside (j : ℕ) (_ : j < N) (i) : S (j+1) i ⊆ S j i :=
    a.mono i (by omega) (rad_mono hr (Nat.le_succ _))
  have tr (j) (hj : j < N) (i) (b) (hb : b ∈ S (j+1) i) (c) (hc : c ∈ S (j+1) i) :
      c*b ∈ S j i := by
    have h := a.mul i _ _ (Nat.le_add_right _ _) (rad_pos hr _) b hb c hc
    rw [rad_step,show d+16*(N-(j+1))+16 = d+16*(N-j) by omega] at h
    exact h
  have nm (j) (hj : j < N) (i) (b) (hb : b ∈ S (j+1) i) (c) (hc : c ∈ Y i) :
      c*b*c⁻¹ ∈ S j i := by
    have h := a.conj i _ _ (Nat.le_add_right _ _) (rad_pos hr _) b hb c hc
    rw [rad_step,show d+16*(N-(j+1))+16 = d+16*(N-j) by omega] at h
    exact h
  have fit (j) (_ : j < N) (i) : S (j+1) i ⊆ a.sets i (d+16*N) (r:ℝ)⁻¹ := by
    apply a.mono i (by omega)
    simpa only [rad,pow_zero,one_mul] using rad_mono hr (Nat.zero_le (j+1))
  obtain ⟨j,hj,p,hp,b⟩ := Matching.join_layers T S (fun j => S (j+1)) (fun _ => Y)
    he he1 hn (fun j _ => one j) inside tr nm (fun _ _ _ => Finset.Subset.refl _)
    fit (fun _ _ _ => Finset.Subset.refl _) hf hg hu us hv ht hL
  exact ⟨_,Family.relax T b.trans (by positivity) le_rfl
    (fun i => a.mono i (Nat.le_add_right _ _) (rad_mono hr hj)),b.normals,b.covered⟩

#print axioms Layers.join
end ConcreteF.JointWindow
