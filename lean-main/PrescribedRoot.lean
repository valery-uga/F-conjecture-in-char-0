import MainTheorem
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Choosing the primitive root in the ground field

Theorem 1.1 quantifies over all coefficient embeddings. Here the root
may be specified first. The source is Mathlib's ℚ(ζ₃ₚ) and the chosen
source primitive root may be any of its primitive roots of order 3p.
-/

open AlgebraicGeometry
open RationalSections RationalSections.LabelHeight
noncomputable section
namespace ZeroMain

universe u
variable {L : Type u} [Field L] [CharZero L]

theorem embedding_at_root {n : ℕ} (hn : 0 < n)
    {ζ : CyclotomicField n ℚ} (hζ : IsPrimitiveRoot ζ n)
    {ξ : L} (hξ : IsPrimitiveRoot ξ n) :
    ∃! σ : CyclotomicField n ℚ →ₐ[ℚ] L, σ ζ = ξ := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  let e := hζ.embeddingsEquivPrimitiveRoots L (Polynomial.cyclotomic.irreducible_rat hn)
  let v : ↥(primitiveRoots n L) := ⟨ξ, (mem_primitiveRoots hn).mpr hξ⟩
  refine ⟨e.symm v, congrArg Subtype.val (e.apply_symm_apply v), ?_⟩
  intro τ h
  apply e.injective
  rw [e.apply_symm_apply]
  exact Subtype.ext h

/-- The threshold is independent of the chosen primitive root in L.
The final universal quantifier allows any morphism with the stated
generic configuration, without reference to a choice of extension. -/
theorem theorem_1_1_at_root {p : ℕ} (hp : p.Prime) (large : 2^816 < p)
    (z : ℕ → RatFunc (OneField.field p)) (hz : Function.Bijective z)
    (h₀ : z 0 = 0) (h₁ : z 1 = 1) (h₂ : z 2 = RatFunc.X) :
    ∃ N : ℕ, 3 ≤ N ∧
    ∀ (L : Type u) [Field L] [IsAlgClosed L] [CharZero L]
      (ζ : OneField.field p) (_ : IsPrimitiveRoot ζ (3*p))
      (ξ : L) (_ : IsPrimitiveRoot ξ (3*p)),
      ∃ σ : OneField.field p →ₐ[ℚ] L, σ ζ = ξ ∧
      ∀ m ≥ N, ∀ M : Space L (Fin m), M.StandardFacts →
        let x := fun i : Fin m => mapRatFunc σ.toRingHom (z i.val)
        (∃! f : M.Curve, M.Realizes x f) ∧
        ∀ f : M.Curve, M.Realizes x f →
          IsClosedImmersion f.val ∧ M.cycle f ∉ M.classes.FCone := by
  obtain ⟨N, hN, done⟩ := theorem_1_1.{u} hp large z hz h₀ h₁ h₂
  refine ⟨N, hN, ?_⟩
  intro L _ _ _ ζ hζ ξ hξ
  obtain ⟨σ, eq, _⟩ := embedding_at_root (Nat.mul_pos (by decide) hp.pos) hζ hξ
  refine ⟨σ, eq, ?_⟩
  intro m hm M G x
  obtain ⟨hf, huniq⟩ := c_spec σ.toRingHom z hz.1 G
  refine ⟨⟨_, hf, huniq⟩, ?_⟩
  intro f h
  rw [huniq f h]
  exact done m hm L σ.toRingHom M G

#print axioms theorem_1_1_at_root
end ZeroMain
