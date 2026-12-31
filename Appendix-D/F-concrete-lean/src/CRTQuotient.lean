import FRAvg
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Index

/-!
# Finite rings of prime-power residues

A finite place P is a nonzero prime ideal in the ring of integers.
At any positive depth m, reduction modulo P is a surjective map from the
finite local quotient by P^m. Its kernel is precisely the set of nonunits.
Uniform draws on the whole ring reduce to uniform draws on the residue field.
-/

open scoped NumberField Classical BigOperators
open NumberField RationalSections
open RationalSections.Localization (PrimeOf)
open ConcreteF.Final
noncomputable section
namespace ConcreteF.CRT

section
variable {A B : Type*} [CommRing A] [CommRing B] [Fintype A] [Fintype B]

/-- Every fiber of a surjective homomorphism contributes equally to the
uniform average. The double averaging proof only uses translations. -/
theorem expect_surjective (f : A →+* B) (hf : Function.Surjective f) (g : B → ℝ) :
    (𝔼 x, g (f x)) = 𝔼 y, g y := by
  have eq (y : B) : (𝔼 x : A, g (f x + y)) = 𝔼 x : A, g (f x) := by
    obtain ⟨a,rfl⟩ := hf y
    exact Fintype.expect_equiv (Equiv.addRight a) _ (fun x => g (f x))
      (fun x => congrArg g (map_add f x a).symm)
  have eq' (x : A) : (𝔼 y : B, g (f x + y)) = 𝔼 y : B, g y :=
    Fintype.expect_equiv (Equiv.addLeft (f x)) _ g (fun _ => rfl)
  have e := expect_swap (fun (x : A) (y : B) => g (f x+y))
  simp only [eq,eq',Fintype.expect_const] at e
  exact e.symm

theorem prob_surjective (f : A →+* B) (hf : Function.Surjective f) (P : B → Prop) :
    prob (fun x => P (f x)) = prob P :=
  expect_surjective f hf (fun x => flag (P x))

theorem prob_fiber (f : A →+* B) (hf : Function.Surjective f) (y : B) :
    prob (fun x => f x = y) = (Fintype.card B : ℝ)⁻¹ := by
  rw [prob_surjective f hf (fun b => b = y), prob, Fintype.expect_eq_sum_div_card]
  simp [flag]

end

variable {k : Type*} [Field k] [NumberField k]

/-- Residue field of the prime ideal. -/
abbrev res (P : PrimeOf k) := 𝓞 k ⧸ P.asIdeal

/-- Residue ring at depth m. -/
abbrev R (P : PrimeOf k) (m : ℕ) := 𝓞 k ⧸ P.asIdeal ^ m

instance (priority := low) resField (P : PrimeOf k) : Field (res P) :=
  Ideal.Quotient.field P.asIdeal

instance (priority := low) resFintype (P : PrimeOf k) : Fintype (res P) :=
  Fintype.ofFinite _

instance (priority := low) ringFintype (P : PrimeOf k) (m : ℕ) :
    Fintype (R P m) := by
  letI : Finite (R P m) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian P.asIdeal) m
  exact Fintype.ofFinite _

def red (P : PrimeOf k) (m : ℕ) : 𝓞 k →+* R P m :=
  Ideal.Quotient.mk _

theorem red_surjective (P : PrimeOf k) (m : ℕ) : Function.Surjective (red P m) :=
  Ideal.Quotient.mk_surjective

variable (P : PrimeOf k) (m : ℕ) [NeZero m]

instance (priority := low) ringNontrivial : Nontrivial (R P m) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro eq
  have sub : P.asIdeal ^ m ≤ P.asIdeal := Ideal.pow_le_self (NeZero.ne m)
  rw [eq] at sub
  exact P.isMaximal.ne_top (top_unique sub)

def projection : R P m →+* res P :=
  Ideal.Quotient.factor (Ideal.pow_le_self (NeZero.ne m))

theorem projection_surjective : Function.Surjective (projection P m) :=
  Ideal.Quotient.factor_surjective _

@[simp] theorem projection_red (x : 𝓞 k) :
    projection P m (red P m x) = Ideal.Quotient.mk P.asIdeal x :=
  Ideal.Quotient.factor_mk _ x

theorem projection_unit (x : R P m) :
    IsUnit x ↔ projection P m x ≠ 0 := by
  obtain ⟨a,rfl⟩ := red_surjective P m x
  rw [projection_red, ← isUnit_iff_ne_zero]
  exact Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk P.asIdeal (NeZero.ne m)

theorem projection_nonunit (x : R P m) :
    ¬IsUnit x ↔ projection P m x = 0 := by
  rw [projection_unit, not_ne_iff]

instance (priority := low) ringLocal : IsLocalRing (R P m) := by
  apply IsLocalRing.of_nonunits_add
  intro a b x y
  apply (projection_nonunit P m (a+b)).mpr
  rw [map_add, (projection_nonunit P m a).mp x, (projection_nonunit P m b).mp y, zero_add]

/-- Exact exceptional rate at every positive depth. -/
theorem nonunitRate_eq :
    nonunitRate (R P m) = (Fintype.card (res P) : ℝ)⁻¹ := by
  rw [nonunitRate]
  exact (prob_congr (projection_nonunit P m)).trans
    (prob_fiber _ (projection_surjective P m) _)

theorem nonunitRate_eq_natCard :
    nonunitRate (R P m) = (Nat.card (𝓞 k ⧸ P.asIdeal) : ℝ)⁻¹ := by
  rw [Nat.card_eq_fintype_card, nonunitRate_eq]

theorem rate_bound {p : ℕ} (hp : p.Prime) {w : k} (hw : IsPrimitiveRoot w p) :
    nonunitRate (R P m) ≤ (p : ℝ)⁻¹ := by
  rw [nonunitRate_eq_natCard]
  exact inv_anti₀ (Nat.cast_pos.mpr hp.pos)
    (Nat.cast_le.mpr (OneField.residue_bound hp hw P.asIdeal))

#print axioms projection_unit
#print axioms ringLocal
#print axioms nonunitRate_eq
#print axioms rate_bound
end ConcreteF.CRT
