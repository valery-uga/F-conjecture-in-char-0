import ColorReassign

open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.SecondChart (sec)
open ConcreteF.LinearChild
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Colors
set_option maxHeartbeats 800000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p : ℕ}

theorem boundary (core : Core T) (big : primeP ≤ p) (room : jump 1000 p ≤ actionDepth) :
    mass T.wt (fun u => Cert (plane p) (T.colors u) ∧
      u.1.val ∉ T.safeOut omegaK actionDepth) ≤ loss p := by
  have hi := Regular.p100 big
  have early : p+9 ≤ actionDepth :=
    (SecondChart.plus_nine hi).trans ((P_le_jump 1000 _).trans room)
  have dep : 0 < actionDepth := by omega
  let L := fun j : Menu p => fun u => active T j u ∧ u.1.val ∉ T.safeOut omegaK actionDepth
  have each (j : Menu p) : mass T.wt (L j) ≤ 1/actionDepth := by
    by_cases g : good j
    · have cap (z : ↥(points p)) : sec z.val ∈ opSet omegaK actionDepth :=
        opSet_mono _ (by omega : p+2 ≤ actionDepth) (short z le_rfl).sec_mem
      have inc : {sec j.1.val,sec j.2.1.val,sec j.2.2.val} ⊆ opSet omegaK actionDepth := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨cap _,cap _,cap _⟩
      have h := core.boundary.anchor_out core.tests dep (active T j) inc (fun _ a => a.2.2.1)
      rw [good_height g] at h
      exact h
    have none (u) : ¬ L j u := fun h => g h.1.2.1
    simp only [mass,flag_false (none _),mul_zero,Finset.sum_const_zero]
    positivity
  refine (Pencil.mass_pos T.wt_nn ?_).trans ((mass_exists_le _ T.wt_nn L).trans
    ((Finset.sum_le_sum (fun j _ => each j)).trans ?_))
  · rintro u pos ⟨c,b⟩
    obtain ⟨j,h⟩ := LinearChild.choose core early u pos c
    exact ⟨j,h,b⟩
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one,loss,← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  have cost : P (P (P p)) ≤ actionDepth :=
    (P.mono (P.mono (P_le_jump 0 _))).trans ((Budget.ground_le_E _).trans
      ((Price.budget ((P_le_jump 0 _).trans (jump_twice _ _))).trans
        ((jump_order (by decide) _).trans room)))
  exact_mod_cast (Nat.mul_le_mul (number hi) ((P.grows p).trans (P.grows _))).trans
    ((Row.Sc.pow_le_P (hi.trans ((P.grows p).trans (P.grows _))) (by decide : 2 ≤ 125) |>.trans cost) |>.trans' (by rw [pow_two]))

#print axioms boundary
end ConcreteF.Windows.Colors
