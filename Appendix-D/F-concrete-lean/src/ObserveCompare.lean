import ObserveNormal
import FluctuationTransfer
import FluctuationScarce

/-! The finite measure on the disjoint union of charts used by Note P. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {J : Type} [Fintype J]
    {C : J → Chart T} {U : Finset (Posn Ground)} {i N : ℕ} {s : Schedule N} {e : ℝ}

namespace Profiles
variable (p : Profiles C s i e)

theorem compare (supp : supported C U) (norm : ∑ j, sqNorm T (C j).f ≤ 1)
    (he : 0 ≤ e) {a : ℝ} (ha : 0 < a) (price : 200*(1+a⁻¹)*e ≤ a)
    (j : J → Slot) (u : J → RatFunc Ground) (test : ∀ k, u k ∈ (C k).tests s i) :
    Fluct.Compare (density C U) (p.freq U j) (event C U j u) a := by
  intro w unit lip
  let V := fun k (y : Slot → ℝ) => w (y (j k))
  let W := fun k => weight (T:=T) (V k) (p.p k).freq
  let X := fun k => shift T ((C k).action (u k)) ((C k).indicator (j k))
  let Y := fun k => (p.p k).freq (j k)
  have b (k x) : |W k x| ≤ 1 := by
    unfold W weight V
    rw [abs_of_nonneg (unit _).1]
    exact (unit _).2
  have l (k) : Lip a⁻¹ (V k) := by
    intro x y
    rw [←div_eq_inv_mul,le_div_iff₀ ha,mul_comm]
    exact (lip _ _).trans (Finset.single_le_sum
      (f:=fun i => |x i - y i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (j k)))
  have bound := (p.weighted he norm j u test (inv_nonneg.mpr ha.le) V l b).trans price
  have eq : wgt (density C U) (fun z => w (p.freq U j z) * (flag (event C U j u z) - p.freq U j z)) =
      ∑ k, (read T (C k).f (W k) (X k) - read T (C k).f (W k) (Y k)) := by
    rw [Finset.sum_sub_distrib,←density_read supp W X,←density_read supp W Y]
    simp only [wgt,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [←mul_sub,←mul_sub]
    have h : sampleAt U X z = flag (event C U j u z) := event_shift _ _ _
    rw [h]
    rfl
  rw [eq]
  exact (Finset.abs_sum_le_sum_abs _ _).trans bound

#print axioms compare
end Profiles
end ConcreteF.Windows.Observe
