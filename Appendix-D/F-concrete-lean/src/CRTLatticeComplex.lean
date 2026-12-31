import CRTLatticeBound

/-!
# Applying the cell partition in the original complex coordinates
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

abbrev ComplexPoint (P : Finset Place) := ComplexArch × (↥P → Ground)

variable {P : Finset Place} {M N t : ℕ}

def convert (z : ComplexPoint P) : Point P := (archEquiv.symm z.1,z.2)

def complexRound (hm : 0 < M) (hn : 0 < N) (z : ComplexPoint P) :=
  round P hm hn (convert z)

theorem map_arch (N : ℕ) (x : Ground) (v : InfinitePlace Ground) :
    archEquiv (map P N x).1 v = v.embedding x / N := by
  have e : (map P N x).1 = ((N:ℝ)⁻¹) • coordinates x := by
    funext i
    change coordinates x i / N = (N:ℝ)⁻¹ * coordinates x i
    exact div_eq_inv_mul _ _
  rw [e,map_smul,Pi.smul_apply,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,archEquiv_coordinates,div_eq_inv_mul]

theorem round_error (hm : 0 < M) (hn : 0 < N) (z : ComplexPoint P)
    (v : InfinitePlace Ground) :
    ‖z.1 v - v.embedding (complexRound hm hn z) / N‖ ≤ (dimD:ℝ)*((M:ℝ)/N) := by
  let y := convert z
  let x := round P hm hn y
  let r := (y - map P N x).1
  have close (i : Fin dimD) : |r i| ≤ (M:ℝ)/N := by
    have h : 0 ≤ r i ∧ r i < (M:ℝ)/N := (round_spec P hm hn y).2.1 i
    rw [abs_of_nonneg h.1]
    exact h.2.le
  have bound := value_bound r close v
  change ‖archEquiv (archEquiv.symm z.1 - (map P N x).1) v‖ ≤ _ at bound
  rw [map_sub,Pi.sub_apply,ContinuousLinearEquiv.apply_symm_apply,map_arch] at bound
  exact bound

theorem round_finite_error (hm : 0 < M) (hn : 0 < N) (z : ComplexPoint P)
    (v : ↥P) :
    valAt v.val (z.2 v - complexRound hm hn z) ≤ valAt v.val M :=
  (round_spec P hm hn (convert z)).2.2 v

theorem inverse_size (ht : primeP ≤ t) : inverseCost*t ≤ E t := by
  have b : 100 ≤ t := (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans ht)
  have lo : 2 ≤ t := (by decide : 2 ≤ 100).trans b
  have n := (Within.start lo ((by decide : 3 ≤ 100).trans b)).mul (Within.start lo ht)
  have d := dimWithin ht
  have cost := (n.mul (d.mul ((d.mul d).pow (n.weaken boundExponent_eq.le)))).mul (Within.start lo (Nat.le_refl t))
  exact cost.pay (Nat.le_trans (by decide) b)

theorem convert_bound (ht : primeP ≤ t) (z : ComplexPoint P)
    (arch : ∀ v, ‖z.1 v‖ ≤ (t:ℝ)) (finite : ∀ v, valAt v.val (z.2 v) ≤ (t:ℝ)) :
    Bounded P (E t) (convert z) := by
  refine ⟨fun i => ?_,fun v => (finite v).trans (Nat.cast_le.mpr (E.grows _))⟩
  exact (inverse_value_bound z.1 arch i).trans (by exact_mod_cast inverse_size ht)

theorem complexRound_short (ht : primeP ≤ t)
    (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (hm : 0 < M) (hn : 0 < N) (m : M ≤ t) (n : N ≤ t) (z : ComplexPoint P)
    (arch : ∀ v, ‖z.1 v‖ ≤ (t:ℝ)) (finite : ∀ v, valAt v.val (z.2 v) ≤ (t:ℝ)) :
    RatFunc.C (complexRound hm hn z) ∈ opSet omegaK (E (E t)) :=
  round_short (ht.trans (E.grows _)) (fun v hv => (cap v hv).trans (E.grows _))
    hm hn (m.trans (E.grows _)) (n.trans (E.grows _)) (convert_bound ht z arch finite)

#print axioms round_error
#print axioms complexRound_short
end ConcreteF.CRT.Lattice
