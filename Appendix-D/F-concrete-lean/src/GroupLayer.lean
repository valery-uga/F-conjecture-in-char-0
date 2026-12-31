import GroupFinal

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
variable {K : ExplicitCurve.Size}
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {I : Type} [Fintype I] {d r j N : ℕ}

def rad (r i : ℕ) := (100^i*(r:ℝ))⁻¹

theorem rad_pos (hr : 0 < r) (j : ℕ) : 0 < rad r j := by unfold rad; positivity

theorem rad_step (r j : ℕ) : 100 * rad r (j+1) = rad r j := by
  unfold rad
  rw [pow_succ',mul_assoc,mul_inv]
  ring

theorem rad_mono (hr : 0 < r) {a b : ℕ} (h : a ≤ b) : rad r b ≤ rad r a := by
  apply inv_anti₀ (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)

theorem rad_low (big : primeP ≤ r) (le : N ≤ r) :
    (E (E r):ℝ)⁻¹ ≤ rad r N := by
  have hi := Regular.p100 big
  have u := CRT.Within.start (primeP_prime.two_le.trans big) (le_refl _)
  have h : 100^N*r ≤ E r := (((u.weaken hi).pow (u.weaken le)).mul u).pay (by omega)
  have pr := primeP_prime.pos.trans_le big
  exact inv_anti₀ (by positivity) (by exact_mod_cast h.trans (E.grows _))

theorem layer_cost (big : primeP ≤ r) (le : N ≤ r) :
    rise K j (E (E r)) + 16*N ≤ rise K (j+5) r := by
  have upper : rise K j (E (E r)) ≤ rise K (j+3) r :=
    ((rise K j).mono (Price.budget (E_le_jump 0 r))).trans (rise_after K (by omega) (by omega))
  have a := (rise K (j+3)).grows r
  have hi := (Regular.p100 big).trans a
  have u := CRT.Within.start (by omega : 2 ≤ rise K (j+3) r) (le_refl _)
  exact ((u.weaken upper).add ((u.weaken (by omega : 16 ≤ rise K (j+3) r)).mul
    (u.weaken (le.trans a)))).pay (by omega) |>.trans
    ((rise_round K le_rfl).trans (rise_order K (by omega) _))

structure Layers (I : Type) (Y : I → Finset (Posn Ground)) (d : ℕ) where
  sets : I → ℕ → ℝ → Finset (Posn Ground)
  one : ∀ i b z, 0 < z → 1 ∈ sets i b z
  mono : ∀ i {b c z w}, b ≤ c → z ≤ w → sets i b z ⊆ sets i c w
  mul : ∀ i b z, d ≤ b → 0 < z → ∀ a ∈ sets i b z, ∀ x ∈ sets i b z,
    x*a ∈ sets i (b+16) (100*z)
  conj : ∀ i b z, d ≤ b → 0 < z → ∀ a ∈ sets i b z, ∀ y ∈ Y i,
    y*a*y⁻¹ ∈ sets i (b+16) (100*z)

#print axioms layer_cost
end ConcreteF.JointWindow
