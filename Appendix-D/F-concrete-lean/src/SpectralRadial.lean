import SpectralExperiment
import CRTNorm

/-!
# Explicit local generators for the actual number field

The real-valued absolute value of 2 at a complex place equals 2.
At a finite place the reciprocal of the residue characteristic has
absolute value at least the residue cardinality.
-/

open scoped Classical NumberField BigOperators
open ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed ConcreteF.CRT
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

def radial : AllPlaces Ground → Groundˣ
 | .inl _ => Units.mk0 ((2:ℕ):Ground) (Nat.cast_ne_zero.mpr (by decide))
 | .inr v => Units.mk0 ((charAt v:Ground)⁻¹)
      (inv_ne_zero (Nat.cast_ne_zero.mpr (charAt_pos v).ne'))

theorem radial_ge (v : AllPlaces Ground) : 2 ≤ placeNorm v (radial v).val := by
  cases v with
  | inl v =>
    change 2 ≤ v (((2:ℕ):Ground))
    rw [NumberField.InfinitePlace.map_natCast,Nat.cast_ofNat]
  | inr v =>
    have z := (norm_le_iff_mem v 1 (charAt v)).mpr (by simpa using charAt_mem v)
    rw [map_natCast,width,pow_one] at z
    have lb : 2 ≤ (Ideal.absNorm v.asIdeal:ℝ) :=
      by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    change 2 ≤ placeNorm (.inr v) (charAt v:Ground)⁻¹
    rw [map_inv₀]
    refine lb.trans ?_
    have b : 0 < (Ideal.absNorm v.asIdeal:ℝ) := by linarith
    have nz := (placeNorm (.inr v)).pos_iff.mpr
      (Nat.cast_ne_zero.mpr (charAt_pos v).ne' : (charAt v:Ground) ≠ 0)
    exact (le_inv_comm₀ b nz).mpr z

variable {d n : ℕ} {S : Places}

theorem radial_small (hd : 2 ≤ d) (v : AllPlaces Ground)
    (cap : ∀ u : PrimeOf Ground, v = .inr u → Ideal.absNorm u.asIdeal + 1 ≤ d) :
    Budget omegaK d (radial v) := by
  rcases v with v|v
  · change RatFunc.C ((2:ℕ):Ground) ∈ opSet omegaK d
    rw [map_natCast]
    exact opSet_mono _ hd (nat_depth omegaK 2)
  have e := cap v rfl
  have le : charAt v ≤ Ideal.absNorm v.asIdeal := by
    apply (charAt_le_card v).trans
    rw [← Nat.card_eq_fintype_card,Ideal.absNorm_apply]
    exact le_rfl
  change RatFunc.C ((charAt v:Ground)⁻¹) ∈ opSet omegaK d
  rw [map_inv₀,map_natCast]
  exact opSet_mono _ (Nat.le_trans (Nat.add_le_add_right le _) e) (opSet_inv (nat_depth _ _))

theorem mem_generators (a : Groundˣ) : a ∈ multipliers d ↔ Budget omegaK d a := by
  rw [multipliers,Finset.mem_preimage,scalars,Finset.mem_preimage,Budget]

abbrev Gen (d : ℕ) := ↥(multipliers d)

def basisGen (S : Places) (d : ℕ) (_v : ↥S) (a : Gen d) := a.val

theorem basisGen_small (v : ↥S) (a : Gen d) :
    RatFunc.C (basisGen S d v a).val ∈ opSet omegaK d :=
  (mem_generators a.val).mp a.property

def signGen (hd : 2 ≤ d) (_ : ↥S) : Gen d :=
  ⟨-1,(mem_generators _).mpr (by
    change RatFunc.C (-1:Ground) ∈ opSet omegaK d
    rw [map_neg,map_one]
    exact opSet_mono _ (by omega : 0+1 ≤ d) (opSet_neg (opSet_one _ 0)))⟩

def radiusGen (hd : 2 ≤ d)
    (cap : ∀ u : PrimeOf Ground, Sum.inr u ∈ S → Ideal.absNorm u.asIdeal + 1 ≤ d)
    (v : ↥S) : Gen d :=
  ⟨radial v.val,(mem_generators _).mpr (radial_small hd _ (fun u e => cap u (e ▸ v.property)))⟩

section
local instance (priority := 2000) genDecEq : DecidableEq Groundˣ :=
  fun a b => Classical.propDecidable (a = b)

theorem basisGen_member {Y : Cut ↥S → Finset Groundˣ} (hY : Eligible S d n Y)
    (φ : ↥S → Groundˣ → Groundˣ) (v : ↥S) :
    ∀ u ∈ liftNeeded Y φ v, ∃ a ∈ multipliers d, φ v a = u := by
  intro u hu
  obtain ⟨C,_,t⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp t
  have b : a ∈ multipliers d := (mem_generators _).mpr (hY.insert_small ha)
  exact ⟨a,b,rfl⟩
end

theorem basisGen_covers {Y : Cut ↥S → Finset Groundˣ} (hY : Eligible S d n Y)
    (φ : ↥S → Groundˣ → Groundˣ) (v : ↥S) :
    liftNeeded Y φ v ⊆ generators (liftedGen φ (basisGen S d)) v := by
  intro u hu
  obtain ⟨a,b,rfl⟩ := basisGen_member hY φ v u hu
  exact Finset.mem_image.mpr ⟨⟨a,b⟩,Finset.mem_univ _,rfl⟩

#print axioms radial_ge
#print axioms radial_small
#print axioms basisGen_covers
end ConcreteF.TriEnergy.Spectral
