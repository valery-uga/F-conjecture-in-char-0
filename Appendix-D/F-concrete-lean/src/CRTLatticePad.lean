import CRTLatticeModelCost
import ResidualPad

/-!
# Extending an earlier choice of mesh to a larger collection of places

The original size C controls the comparison error, the radii of the
reference box and the number of active coordinates. Inactive multipliers
are exactly one and cost no additional loss. The final grid may be
constructed later with a separate larger budget for the additional primes.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open ConcreteF.TriEnergy.Residual
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1600000
attribute [local irreducible] ConcreteF.dimD

variable {P : Finset Place} {C : ℕ}

def paddedIdele (M : Mesh P) (T : M.Net) (active : Set ↥P) (s : M.Index T) :
    Idele P where
  val := M.paddedMultiplier T active s
  inv := (fun i => ((M.paddedMultiplier T active s).1 i)⁻¹,
    fun v => ((M.paddedMultiplier T active s).2 v)⁻¹)
  val_inv := by
    apply Prod.ext
    · funext i
      exact mul_inv_cancel₀ ((M.padded_nonzero T active s).1 i)
    · funext v
      exact mul_inv_cancel₀ ((M.padded_nonzero T active s).2 v)
  inv_val := by
    apply Prod.ext
    · funext i
      exact inv_mul_cancel₀ ((M.padded_nonzero T active s).1 i)
    · funext v
      exact inv_mul_cancel₀ ((M.padded_nonzero T active s).2 v)

theorem padded_action (M : Mesh P) (T : M.Net) (active : Set ↥P)
    (s : M.Index T) (x : Space P) :
    paddedIdele M T active s • x = M.paddedMultiplier T active s * x := rfl

theorem padded_coordinates (M : Mesh P) (T : M.Net) (active : Set ↥P)
    (s : M.Index T) (v : ↥P) :
    (paddedIdele M T active s).val.2 v =
      if v ∈ active then (meshIdele M T s).val.2 v else 1 := rfl

theorem padded_idle (M : Mesh P) (T : M.Net) (active : Set ↥P)
    (s : M.Index T) (v : ↥P) (h : v ∉ active) :
    (paddedIdele M T active s).val.2 v = 1 ∧
    ((paddedIdele M T active s)⁻¹).val.2 v = 1 := by
  have val := (padded_coordinates M T active s v).trans (if_neg h)
  exact ⟨val,show ((paddedIdele M T active s).val.2 v)⁻¹ = 1 by rw [val,inv_one]⟩

theorem model_padded_error (hc : primeP ≤ C) (active : Set ↥P)
    (card : (Finset.univ.filter fun i => i ∈ active).card ≤ C)
    {t : ℝ} (pt : 0 < t) (tol : t⁻¹ ≤ C) :
    (26*Fintype.card (InfinitePlace Ground) +
      2*(Finset.univ.filter (fun i => i ∈ active)).card) * (modelMesh P hc).a ≤ t := by
  have d := count_complex
  unfold dimD at d
  have size : Fintype.card (InfinitePlace Ground) ≤ C := by omega
  have h : 26*(Fintype.card (InfinitePlace Ground):ℝ) +
      2*((Finset.univ.filter (fun i => i ∈ active)).card:ℝ) ≤ 28*C := by
    exact_mod_cast (show 26*Fintype.card (InfinitePlace Ground)+
      2*(Finset.univ.filter (fun i => i ∈ active)).card ≤ 28*C by omega)
  have big := budget_real hc
  have pc := budget_pos hc
  change _ * ((C:ℝ)^3)⁻¹ ≤ t
  apply le_trans _ ((inv_anti₀ (inv_pos.mpr pt) tol).trans_eq (inv_inv _))
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((C:ℝ)^3)⁻¹)).trans ?_
  field_simp
  linarith only [big]

theorem model_padded_split (hc : primeP ≤ C)
    (T : (modelMesh P hc).Net) (active : Set ↥P)
    (card : (Finset.univ.filter fun i => i ∈ active).card ≤ C)
    {t : ℝ} (pt : 0 < t) (tol : t⁻¹ ≤ C)
    {c : ComplexArch} {R : InfinitePlace Ground → ℝ} {d : Locals P} {S : ↥P → ℝ}
    (hR : ∀ i, 0 < R i) (hS : ∀ v, 0 < S v)
    (ac : ∀ i, ‖c i‖ ≤ C) (ar : ∀ i, R i ≤ C) (ai : ∀ i, (R i)⁻¹ ≤ C)
    (fc : ∀ v, ‖d v‖ ≤ C) (fr : ∀ v, S v ≤ C) (fi : ∀ v, (S v)⁻¹ ≤ C)
    (off : ∀ i, i ∉ active → ‖d i‖ ≤ 1 ∧ S i = 1) :
    Split t (fun s x => paddedIdele (modelMesh P hc) T active s • x)
      (box c R d S hS) ((modelMesh P hc).padded active) :=
  (modelMesh P hc).padded_split T active hS (model_admits hc hR hS ac ar ai fc fr fi)
    off (model_padded_error hc active card pt tol) (fun s => ⟨s,fun _ => rfl⟩)

theorem model_padded_bounds (hc : primeP ≤ C) (active : Set ↥P) :
    (∀ i, (modelMesh P hc).e i ≤ 1 ∧ ((modelMesh P hc).e i)⁻¹ ≤ (E C:ℝ)) ∧
    ∀ i, (modelMesh P hc).paddedRadius active i ≤ 1 ∧
      ((modelMesh P hc).paddedRadius active i)⁻¹ ≤ (E C:ℝ) := by
  have one : (1:ℝ) ≤ C := (by norm_num : (1:ℝ) ≤ 100).trans (budget_real hc)
  obtain ⟨ea,ef⟩ := model_reference P hc
  refine ⟨fun i => ⟨inv_le_one_of_one_le₀ (one_le_pow₀ one),ea i⟩,?_⟩
  intro i
  rw [BoxMesh.paddedRadius]
  split
  · exact ⟨((modelMesh P hc).hE' i).le,ef i⟩
  rw [inv_one]
  exact ⟨le_rfl,one.trans (Nat.cast_le.mpr (E.grows _))⟩

theorem model_padded_admits (hc : primeP ≤ C) (active : Set ↥P)
    {D : ℕ} (cost : E C ≤ D) :
    (modelMesh P (hc.trans ((E.grows C).trans cost))).Admits
      (fun _ => 1) (modelMesh P hc).e (fun _ => 1)
      ((modelMesh P hc).paddedRadius active) := by
  have le : (E C:ℝ) ≤ D := Nat.cast_le.mpr cost
  have one : (1:ℝ) ≤ D :=
    ((by norm_num : (1:ℝ) ≤ 100).trans (budget_real hc)).trans
      ((Nat.cast_le.mpr (E.grows _)).trans le)
  obtain ⟨a,b⟩ := model_padded_bounds hc active
  exact model_admits _ (modelMesh P hc).he ((modelMesh P hc).padded_pos active)
    (fun _ => by rw [norm_one]; exact one) (fun i => (a i).1.trans one)
    (fun i => (a i).2.trans le) (fun _ => by rw [norm_one]; exact one)
    (fun i => (b i).1.trans one) (fun i => (b i).2.trans le)

#print axioms model_padded_split
#print axioms model_padded_bounds
#print axioms model_padded_admits
end ConcreteF.CRT.Lattice
