import CRTLatticePad

/-!
# Explicit cost of extending a mesh to later primes

The parameter C is the one fixed at the time of refinement. The later
integer B may also dominate residue sizes of primes added subsequently.
Only the cost of forming the net and bounding its multipliers uses B.
The radii and error for the original refinement stay unchanged.
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1600000
attribute [local irreducible] ConcreteF.dimD

variable {P : Finset Place} {C B : ℕ}

theorem padded_threshold (hc : primeP ≤ C) (cb : C ≤ B)
    {v : ↥P} (cap : Ideal.absNorm v.val.asIdeal ≤ B) :
    ((modelMesh P hc).E v * (modelMesh P hc).threshold v)⁻¹ ≤ (E B:ℝ) := by
  have pos : 1 ≤ (B:ℝ)^dimD :=
    one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 100).trans (budget_real (hc.trans cb)))
  have bound := prime_inverse cap
  change (((C:ℝ)^2)⁻¹ * (‖uniformizerStep v.val ^ C‖ *
    ‖uniformizerStep v.val‖^(C^3)))⁻¹ ≤ (E B:ℝ)
  rw [mul_inv,inv_inv,norm_pow,← pow_add,← inv_pow]
  have e : C+C^3 ≤ B+B^3 := Nat.add_le_add cb (Nat.pow_le_pow_left cb _)
  have p := (pow_le_pow_left₀ (by positivity) bound (C+C^3)).trans
      (pow_le_pow_right₀ pos e)
  have c : (C:ℝ)^2 ≤ (B:ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg C) (Nat.cast_le.mpr cb) _
  exact (mul_le_mul c p (by positivity) (sq_nonneg _)).trans
    (by exact_mod_cast (model_clock (hc.trans cb)).2.2.1)

def paddedNet (hc : primeP ≤ C) (cb : C ≤ B)
    (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ B) : (modelMesh P hc).Net :=
  meshNet (modelMesh P hc) ((hc.trans cb).trans (E.grows B))
    (fun v hv => (cap v hv).trans (E.grows B))
    (fun _ => (model_UV hc).trans (Nat.cast_le.mpr (E.mono cb)))
    (fun v => padded_threshold hc cb (cap _ v.property))

theorem padded_card (hc : primeP ≤ C) (cb : C ≤ B)
    (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ B) :
    Fintype.card ((modelMesh P hc).Index (paddedNet hc cb cap)) ≤ E (E (netDepth (E B))) :=
  mesh_size_budget (modelMesh P hc) ((hc.trans cb).trans (E.grows B))
    (fun v hv => (cap v hv).trans (E.grows B))
    (fun _ => (model_UV hc).trans (Nat.cast_le.mpr (E.mono cb)))
    (fun v => padded_threshold hc cb (cap _ v.property))
    (fun _ => (model_UV hc).trans (Nat.cast_le.mpr (E.mono cb)))
    (fun i => (model_grid_inv P hc i).trans (Nat.cast_le.mpr (E.mono cb)))

private theorem model_arch_upper (hc : primeP ≤ C)
    (T : (modelMesh P hc).Net) (s : (modelMesh P hc).Index T)
    (v : InfinitePlace Ground) :
    ‖(meshIdele (modelMesh P hc) T s).val.1 v‖ ≤ (E (E C):ℝ) := by
  let t := E C
  have b : 100 ≤ t := (budget100 hc).trans (E.grows _)
  have one : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have next : (t:ℝ) ≤ E t := Nat.cast_le.mpr (E.grows _)
  have bound : 2*(1+t*t)*t ≤ E t := by
    have lo : 2 ≤ t := by omega
    have m := Within.start lo (Nat.le_refl t)
    have z := Within.start lo (show 1 ≤ t by omega)
    have a := ((Within.start lo lo).mul (z.add (m.mul m))).mul m
    exact a.pay (Nat.le_trans (by decide) b)
  refine (mesh_arch_bound (modelMesh P hc) T s v).1.trans (max_le (one.trans next) ?_)
  have n : (gridSize (modelMesh P hc) v : ℝ) ≤ 1 + (t:ℝ)*t := by
    exact_mod_cast gridSize_bound (modelMesh P hc) (fun _ => model_UV hc)
      (model_grid_inv P hc) v
  have g := archGrid_pos (modelMesh P hc) v
  refine le_trans ?_ (show 2*(1+(t:ℝ)*t)*t ≤ (E t:ℝ) by exact_mod_cast bound)
  gcongr
  exact model_grid P hc v

/-- Only active primes require size bounds for the actual multiplier. -/
theorem padded_multipliers (hc : primeP ≤ C) (cb : C ≤ B)
    (T : (modelMesh P hc).Net) (active : Set ↥P)
    (cap : ∀ v ∈ active, Ideal.absNorm v.val.asIdeal ≤ B)
    (s : (modelMesh P hc).Index T) :
    Capped (paddedIdele (modelMesh P hc) T active s).val (E (E C)) ∧
    Capped ((paddedIdele (modelMesh P hc) T active s)⁻¹).val (E B) := by
  let M := modelMesh P hc
  have one : 1 ≤ (E C:ℝ) := ((by norm_num : (1:ℝ) ≤ 100).trans
    (budget_real hc)).trans (Nat.cast_le.mpr (E.grows C))
  have m : (E C:ℝ) ≤ E B := Nat.cast_le.mpr (E.mono cb)
  have n : (E C:ℝ) ≤ E (E C) := Nat.cast_le.mpr (E.grows _)
  refine ⟨⟨model_arch_upper hc T s,?_⟩,⟨?_,?_⟩⟩
  · intro v
    rw [padded_coordinates]
    split
    · exact (mesh_finite_bound M T s v).1.trans ((max_le one (model_UV hc)).trans n)
    rw [norm_one]
    exact one.trans n
  · intro i
    exact (mesh_arch_bound M T s i).2.trans ((max_le one (model_grid_inv P hc i)).trans m)
  · intro v
    by_cases h : v ∈ active
    · have pos := M.threshold_pos v
      have small := mul_le_of_le_one_left pos.le (M.hE' v).le
      have inv := (inv_anti₀ (mul_pos (M.hE v) pos) small).trans
        (padded_threshold hc cb (cap v h))
      change ‖((paddedIdele M T active s).val.2 v)⁻¹‖ ≤ _
      rw [padded_coordinates, if_pos h]
      exact (mesh_finite_bound M T s v).2.trans (max_le (one.trans m) inv)
    rw [(padded_idle M T active s v h).2,norm_one]
    exact one.trans m

#print axioms padded_card
#print axioms padded_multipliers
end ConcreteF.CRT.Lattice
