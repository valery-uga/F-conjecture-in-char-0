import SignedCutBundle

/-!
# Skipping inner scales after external requests

The requested multipliers on a singleton can be large at other places.
The next averaging scale is refined after the current requests. This
refinement leaves the current translation tests and their widths intact.
-/
open scoped Classical BigOperators
open ConcreteF.CRT ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed
open Common (productSet)

variable {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {U S : Places} {d e : ℕ} {t : ℝ}

/-- All dilations close to the identity on A, without any restriction
on their size at other places. -/
def allMul (A : Places) (t : ℝ) (d : ℕ) :=
  (multipliers d).filter fun y => window A t (y.val - 1)

def extMul (D : Groundˣ → Posn Ground) (A : Places) (t : ℝ) (d : ℕ) :=
  (allMul A t d).image D

def allGroups (D : Groundˣ → Posn Ground) (S : Places) (t : ℝ) (d : ℕ)
    (C : Cut ↥S) := extMul D (restrictPlaces C) t d

theorem extMul_mem {y : Posn Ground} :
    y ∈ extMul D S t d ↔ ∃ r : Groundˣ, RatFunc.C (r:Ground) ∈ opSet omegaK d ∧
      window S t (r.val-1) ∧ D r = y := by
  simp only [extMul,allMul,multipliers,scalars,Finset.mem_preimage,Finset.mem_image,
      Finset.mem_filter,and_assoc]

theorem extMul_mono (hd : d ≤ e) : extMul D S t d ⊆ extMul D S t e := by
  intro y hy
  obtain ⟨z,hz,w,rfl⟩ := extMul_mem.mp hy
  exact extMul_mem.mpr ⟨z,opSet_mono _ hd hz,w,rfl⟩

theorem dTest_sub : dTest D U S t d ⊆ extMul D S t d := by
  intro y hy
  obtain ⟨z,hz,w,_,rfl⟩ := dTest_mem.mp hy
  exact extMul_mem.mpr ⟨z,hz,w,rfl⟩

theorem products_mono {A B : Finset (Posn Ground)} (sub : A ⊆ B) (n : ℕ) :
    productSet A n ⊆ productSet B n := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_image₂.mp hx
    exact Finset.mem_image₂.mpr ⟨u,ih hu,v,sub hv,rfl⟩

namespace Layers
variable (L : Layers)

theorem depth_antitone {r s : ℕ} (rs : r ≤ s) : L.atDepth s ≤ L.atDepth r :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left rs _)) _

theorem support_antitone {r s : ℕ} (rs : r ≤ s) :
    L.support act s ⊆ L.support act r :=
  add_mono _ _ (L.depth_antitone rs) (L.denom_pos _) (L.denom_le rs)

/-- Choose the next index using only the current one and the just announced
bound on the scalar multipliers. -/
theorem next_width (r k : ℕ) :
    k * L.components * L.denom r ≤ L.denom (r+1+k) := by
  have hk : k ≤ (4*(L.components+1))^k :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) k)
  rw [denom, denom, pow_add,pow_succ]
  calc
    _ ≤ (4*(L.components+1))^k * (4*(L.components+1)) *
          (L.base * (4*(L.components+1))^r) := by gcongr; omega
    _ = _ := by ring

theorem jump_norm {r s : ℕ} (_rs : r < s) (quick : r+1+scalarBound d ≤ s) :
    (scalarBound d:ℝ) * (L.components * (L.denom s : ℝ)⁻¹) ≤ (L.denom r : ℝ)⁻¹ := by
  have le : scalarBound d * L.components * L.denom r ≤ L.denom s :=
    (L.next_width r (scalarBound d)).trans (L.denom_le quick)
  have a : 0 < (L.denom r : ℝ) := Nat.cast_pos.mpr (L.denom_pos r)
  have b : 0 < (L.denom s : ℝ) := Nat.cast_pos.mpr (L.denom_pos s)
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ b, inv_mul_eq_div, le_div_iff₀ a]
  exact_mod_cast le

def subProducts (act : Ground → Posn Ground) (s : ℕ) :=
  productSet (L.support act s) L.components

theorem subProducts_sub {r s : ℕ} (rs : r < s) :
    L.subProducts act s ⊆ L.products act r :=
  products_mono (L.support_antitone rs) _

theorem far_nm (scale : Scales act D) {r s : ℕ} (rs : r < s)
    (outer : r < L.steps) (hd : primeP ≤ d) (le : d ≤ L.depth)
    (quick : r+1+scalarBound d ≤ s)
    (a : Posn Ground) (ha : a ∈ L.subProducts act s)
    {B : Places} (p : Posn Ground) (hp : p ∈ extMul D B t d) :
    p*a*p⁻¹ ∈ L.support act r := by
  obtain ⟨z,hz,win,rfl⟩ := sum_depth scale L.components a ha
  obtain ⟨y,hy,_,rfl⟩ := extMul_mem.mp hp
  rw [scale.scale, mul_inv_cancel_right]
  apply (placeShifts_mem _ _).mpr
  refine ⟨(y:Ground)*z,?_,?_,rfl⟩
  · rw [map_mul, ← L.depth_next outer]
    have high : L.atDepth s + L.components ≤ L.atDepth (r+1) + L.components :=
      Nat.add_le_add_right (L.depth_antitone rs) _
    exact opSet_mul (opSet_mono _ ((le.trans (L.depth_le _)).trans (Nat.le_add_right _ _)) hy)
      (opSet_mono _ high hz)
  intro v hv
  rw [map_mul]
  exact (mul_le_mul (ground_at hd hy v) (win _ hv) ((placeNorm _).nonneg _)
    (Nat.cast_nonneg _)).trans (L.jump_norm rs quick)

end Layers

#print axioms Layers.next_width
#print axioms Layers.far_nm
end ConcreteF.TriEnergy.Signed
