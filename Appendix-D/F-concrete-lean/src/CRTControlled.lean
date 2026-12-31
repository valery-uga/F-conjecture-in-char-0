import CRTSupport
import CRTWeak

/-!
# Weak approximation controlled by the depths of the input expressions

For the actual field and root, an input constant in the depth-t list has
uniform bounds independent of which expression produced it. One common
depth works for any finite set of places with finite residue sizes ≤ Q.
Every choice avoids at most J excluded values. The error is less than 1/E
at each prescribed place.
-/
open scoped Classical NumberField
open NumberField RationalSections
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.CRT

def precision (t E : ℕ) := (clearing t)^dimD * E + 1
def modulusCap (t Q E : ℕ) := (Q.factorial ^ dimD) ^ precision t E

def uniformDepth (t Q J E : ℕ) : ℕ :=
  let n := 3*primeP
  let N := modulusCap t Q E
  let D := denominator n N (clearing t) J E
  liftDepth n N + (dimD * (2 * (D * scalarBound t)) + 1 + 2*n + 2) + N + D + J + 4

theorem clearing_pos (t : ℕ) : 0 < clearing t := Nat.factorial_pos _

theorem width_precision {E : ℕ} (he : 0 < E) (P : PrimeOf Ground) (t : ℕ) :
    width P (precision t E) < (E:ℝ)⁻¹ * placeNorm (.inr P) (clearing t : Ground) := by
  let m := precision t E
  let δ := (E:ℝ)⁻¹ * placeNorm (.inr P) (clearing t : Ground)
  have hp : 0 < placeNorm (.inr P) (clearing t : Ground) :=
    (placeNorm (.inr P)).pos_iff.mpr (Nat.cast_ne_zero.mpr (clearing_pos t).ne')
  have pd : 0 < δ := mul_pos (by positivity) hp
  have val := finite_inverse_nat P (clearing_pos t)
  rw [ground_dim] at val
  have l : δ⁻¹ < (m:ℝ) := by
    unfold δ m precision
    rw [mul_inv_rev, inv_inv, Nat.cast_add, Nat.cast_one,Nat.cast_mul,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right val (Nat.cast_nonneg E)).trans_lt (lt_add_one _)
  have small : m ≤ (Ideal.absNorm P.asIdeal)^m :=
    Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (NumberField.HeightOneSpectrum.one_lt_absNorm P) m)
  have h : δ⁻¹ < (Ideal.absNorm P.asIdeal : ℝ)^m := l.trans_le (by exact_mod_cast small)
  exact lt_of_lt_of_eq
    ((inv_lt_inv₀ ((inv_pos.mpr pd).trans h) (inv_pos.mpr pd)).mpr h) (inv_inv _)

variable {A V : Type*} [Fintype A] [Fintype V]

theorem uniformDepth_le (π : V → PrimeOf Ground) (inj : Function.Injective π)
    {Q : ℕ} (cap : ∀ v, Ideal.absNorm (π v).asIdeal ≤ Q)
    (σ : A → InfinitePlace Ground) (distinct : Function.Injective σ) (t J E : ℕ) :
    weakDepth A (3*primeP) (modulus π (fun _ => precision t E))
      (clearing t) J (scalarBound t) E ≤ uniformDepth t Q J E := by
  have hm : modulus π (fun _ => precision t E) ≤ modulusCap t Q E := by
    have b := modulus_power_le π inj cap (precision t E)
    rw [ground_dim] at b
    exact b
  have hc : Fintype.card A ≤ dimD := (arch_count σ distinct).trans_eq ground_dim
  unfold weakDepth approxDepth roundingLimit uniformDepth
  dsimp only
  unfold liftDepth denominator amplification
  gcongr

private theorem order_pos : 0 < 3*primeP := Nat.mul_pos (by decide) primeP_prime.pos
private local instance n_nezero : NeZero (3*primeP) := ⟨order_pos.ne'⟩
private local instance n_rat : NeZero ((3*primeP:ℕ):ℚ) := ⟨Nat.cast_ne_zero.mpr order_pos.ne'⟩
private local instance cext : IsCyclotomicExtension {3*primeP} ℚ Ground :=
  CyclotomicField.isCyclotomicExtension (3*primeP) ℚ

/-- The complex targets can be arbitrary points satisfying the archimedean
size bound. The finite targets are bounded by expression depth. -/
theorem controlled_approx {t E Q J : ℕ} (ht : primeP ≤ t) (he : 0 < E)
    (π : V → PrimeOf Ground) (inj : Function.Injective π)
    (cap : ∀ v, Ideal.absNorm (π v).asIdeal ≤ Q)
    (u : V → Ground) (small : ∀ v, RatFunc.C (u v) ∈ opSet omegaK t)
    (σ : A → InfinitePlace Ground) (distinct : Function.Injective σ)
    (b : A → ℂ) (size : ∀ v, ‖b v‖ ≤ (scalarBound t : ℝ))
    (F : Finset Ground) (budget : F.card ≤ J) :
    ∃ x : Ground, x ∉ F ∧ RatFunc.C x ∈ opSet omegaK (uniformDepth t Q J E) ∧
      (∀ v, placeNorm (.inr (π v)) (x - u v) < (E:ℝ)⁻¹) ∧
      ∀ v, ‖(σ v).embedding x - b v‖ < (E:ℝ)⁻¹ := by
  have hn : 2 < 3 * primeP := by have := primeP_prime.pos; omega
  obtain ⟨x,hx,est⟩ := approximation_list hn omegaK_primitive π inj u
    (clearing_pos t) (fun v => ground_clear ht (small v))
    (fun _ => (E:ℝ)⁻¹) (fun _ => precision t E)
    (fun _ => Nat.succ_pos _) (fun v => width_precision he (π v) t)
    σ distinct b size he J
  obtain ⟨j,hj,jf⟩ := avoid_of_inj hx F budget
  obtain ⟨depth,f,a⟩ := est j hj
  exact ⟨x j, jf, opSet_mono _ (uniformDepth_le π inj cap σ distinct _ _ _) depth, f, a⟩

/-- Any finitely many prescribed places, any bounded field targets there.
Only the maximum norm of the requested finite primes enters the final depth. -/
theorem controlled_places {t E Q J : ℕ} (ht : primeP ≤ t) (he : 0 < E)
    (S : Finset (AllPlaces Ground))
    (cap : ∀ P : PrimeOf Ground, Sum.inr P ∈ S → Ideal.absNorm P.asIdeal ≤ Q)
    (u : AllPlaces Ground → Ground) (small : ∀ v ∈ S, RatFunc.C (u v) ∈ opSet omegaK t)
    (F : Finset Ground) (budget : F.card ≤ J) :
    ∃ x : Ground, x ∉ F ∧ RatFunc.C x ∈ opSet omegaK (uniformDepth t Q J E) ∧
      ∀ v ∈ S, placeNorm v (x-u v) < (E:ℝ)⁻¹ := by
  let π : ↥S.toRight → PrimeOf Ground := Subtype.val
  let σ : ↥S.toLeft → InfinitePlace Ground := Subtype.val
  have sub (v : ↥S.toRight) : Sum.inr (π v) ∈ S := Finset.mem_toRight.mp v.property
  have sub' (v : ↥S.toLeft) : Sum.inl (σ v) ∈ S := Finset.mem_toLeft.mp v.property
  obtain ⟨x,avoid,dep,fin,arch⟩ := controlled_approx ht he π Subtype.val_injective
    (fun v => cap _ (sub v)) (fun v => u (.inr (π v))) (fun v => small _ (sub v))
    σ Subtype.val_injective (fun v => (σ v).embedding (u (.inl (σ v))))
    (fun v => ground_arch ht (small _ (sub' v)) (σ v)) F budget
  refine ⟨x,avoid,dep,?_⟩
  rintro (v|v) hv
  · have h := arch ⟨v, Finset.mem_toLeft.mpr hv⟩
    rw [← map_sub, InfinitePlace.norm_embedding_eq] at h
    exact h
  · exact fin ⟨v, Finset.mem_toRight.mpr hv⟩

#print axioms width_precision
#print axioms controlled_approx
#print axioms controlled_places
end ConcreteF.CRT
