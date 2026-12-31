import ArchCandidates

/-! The existing cyclotomic denominator estimate restricts to a common integer denominator for rational parameters. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch.Dom
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}
variable {a e z h s₀ : ℚ}
open NumberField ConcreteF.CRT
variable {D L M N : ℕ} {i : ℤ}


theorem clear_rat (big : primeP ≤ d) (hz : Short d z) :
    ∃ i : ℤ, (i:ℚ) = clearing d * z := by
  obtain ⟨u,eq⟩ := ground_clear big hz.cast
  have h : IsIntegral ℤ (algebraMap ℚ Ground ((clearing d:ℚ)*z)) := by
    rw [map_mul,map_natCast,show (algebraMap ℚ Ground) z = (z:Ground) by simp,←eq]
    exact u.property
  have hi := IsIntegral.tower_bot (algebraMap ℚ Ground).injective h
  obtain ⟨i,e⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨i,by simpa using e⟩

theorem abs_short (big : primeP ≤ d) (hz : Short d z) :
    |z| ≤ (scalarBound d:ℚ) := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace Ground))
  have bound := Signed.ground_at big hz.cast (.inl v)
  rw [norm_rat] at bound
  exact_mod_cast bound

theorem clear_pos (big : primeP ≤ d) (hz : Short d z) (pos : 0 < z) :
    ∃ n : ℕ, (n:ℚ) = clearing d * z ∧ 0 < n ∧ n ≤ clearing d * scalarBound d := by
  obtain ⟨i,e⟩ := clear_rat big hz
  have hp : 0 < (i:ℚ) := e.symm ▸ mul_pos (Nat.cast_pos.mpr (clearing_pos _)) pos
  have ip : 0 < i := by exact_mod_cast hp
  have a : (i.toNat:ℚ) = (i:ℚ) := by exact_mod_cast Int.toNat_of_nonneg ip.le
  refine ⟨i.toNat,a.trans e,by omega,?_⟩
  have up := (le_abs_self z).trans (abs_short big hz)
  have bound := (a.trans e).le.trans (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _))
  exact_mod_cast bound

theorem short_int (le : i.natAbs ≤ d) : Short (d+1) i := by
  rcases le_total 0 i with h|h
  · have eq : ((i.natAbs:ℕ):ℤ) = i := by omega
    have e : (i.natAbs:ℚ) = (i:ℚ) := by rw [←Int.cast_natCast,eq]
    rw [←e]; exact (Short.nat le).mono (Nat.le_succ _)
  have eq : -((i.natAbs:ℕ):ℤ) = i := by omega
  have e : -(i.natAbs:ℚ) = (i:ℚ) := by exact_mod_cast eq
  rw [←e]; exact (Short.nat le).neg

#print axioms clear_pos
end ConcreteF.Windows.Arch.Dom

