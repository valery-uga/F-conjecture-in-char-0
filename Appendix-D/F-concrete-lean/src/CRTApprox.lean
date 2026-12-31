import CRTApproxFinite

/-!
# Quantitative weak approximation with forbidden points

Take a primitive nth root w generating a number field. For n > 2 all infinite
places are complex. A single formula gives J+1 eligible elements of the field
at simultaneous prescribed finite and infinite accuracies, all of bounded
arithmetic depth in w. There is no search over an unbounded sequence.
-/
open scoped Classical NumberField
open NumberField
open RationalSections.Localization (PrimeOf placeNorm)
noncomputable section
namespace ConcreteF.CRT

variable {k V A : Type*} [Field k] [NumberField k] [Fintype V] [Fintype A]
variable {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ k] {w : k}

def weakDepth (A : Type*) [Fintype A] (n N H J M E : ℕ) :=
  approxDepth A n N (denominator n N H J E) J M

/-- Use any depths satisfying the desired absolute errors after clearing.
Targets at the finite places lie in the number field. Targets at the complex
places may be arbitrary complex numbers. -/
theorem approximation_list
    (hn : 2 < n) (hw : IsPrimitiveRoot w n)
    (π : V → PrimeOf k) (inj : Function.Injective π)
    (u : V → k) {H : ℕ} (hh : 0 < H)
    (clear : ∀ v, ∃ y : 𝓞 k, algebraMap (𝓞 k) k y = (H:k) * u v)
    (ε : V → ℝ) (m : V → ℕ) (hm : ∀ v, 0 < m v)
    (prec : ∀ v, width (π v) (m v) < ε v * placeNorm (.inr (π v)) (H:k))
    (σ : A → InfinitePlace k) (distinct : Function.Injective σ)
    (t : A → ℂ) {M : ℕ} (size : ∀ v, ‖t v‖ ≤ (M:ℝ)) {E : ℕ} (he : 0 < E)
    (J : ℕ) :
    ∃ x : ℕ → k, Function.Injective x ∧ ∀ j ≤ J,
      RatFunc.C (x j) ∈ opSet w (weakDepth A n (modulus π m) H J M E) ∧
      (∀ v, placeNorm (.inr (π v)) (x j - u v) < ε v) ∧
      ∀ v, ‖(σ v).embedding (x j) - t v‖ < (E:ℝ)⁻¹ := by
  let N := modulus π m
  let D := denominator n N H J E
  have npos : 0 < N := modulus_pos _ _
  have dpos : 0 < D := denominator_pos hh
  choose y hyv using clear
  obtain ⟨a,da,ha,red_a⟩ := initial_lift hw π m inj y
  let b : A → ℂ := fun v => (D:ℂ)*t v / N
  have size' (v : A) : ‖b v‖ ≤ ((D*M:ℕ):ℝ) := scale_arch npos (size v)
  obtain ⟨z,dz,hz⟩ := arch_approx hw hn σ distinct b size'
  refine ⟨candidate a z N D,candidate_inj _ _ npos dpos,fun j hj => ?_⟩
  refine ⟨candidate_small (A := A) da dz hj, ?_, fun v =>
    shift_arch _ _ _ _ npos (amp_large hh) hj he (ha _) (hz v)⟩
  intro v
  let _ : NeZero (m v) := ⟨(hm v).ne'⟩
  have ph : 0 < placeNorm (.inr (π v)) (H:k) :=
    (placeNorm (.inr (π v))).pos_iff.mpr (Nat.cast_ne_zero.mpr hh.ne')
  apply lt_of_mul_lt_mul_right _ ph.le
  exact (shift_finite (π v) hh (modulus_zero_at π m v) (red_a v) (hyv v) z j).trans_lt (prec v)

theorem avoid_of_inj {X : Type*} {x : ℕ → X} (inj : Function.Injective x)
    {J : ℕ} (F : Finset X) (h : F.card ≤ J) : ∃ j ≤ J, x j ∉ F := by
  by_contra! all_mem
  have sub : (Finset.range (J+1)).image x ⊆ F := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact all_mem j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have lt := (Finset.card_le_card sub).trans h
  rw [Finset.card_image_of_injective _ inj, Finset.card_range] at lt
  exact Nat.not_succ_le_self J lt

def requestedDepth (π : V → PrimeOf k) (H : ℕ) (ε : V → ℝ) (v : V) :=
  accuracy (π v) H (ε v)

def requestBound (A : Type*) [Fintype A] (π : V → PrimeOf k)
    (ε : V → ℝ) (n H J M E : ℕ) :=
  weakDepth A n (modulus π (requestedDepth π H ε)) H J M E

/-- Explicit version using an arbitrary finite forbidden set and an
arbitrary finite collection of complex targets. -/
theorem quantitative_weak
    (hn : 2 < n) (hw : IsPrimitiveRoot w n)
    (π : V → PrimeOf k) (inj : Function.Injective π)
    (u : V → k) {H : ℕ} (hh : 0 < H)
    (clear : ∀ v, ∃ y : 𝓞 k, algebraMap (𝓞 k) k y = (H:k) * u v)
    (ε : V → ℝ) (pos : ∀ v, 0 < ε v)
    (σ : A → InfinitePlace k) (distinct : Function.Injective σ)
    (t : A → ℂ) {M : ℕ} (size : ∀ v, ‖t v‖ ≤ (M:ℝ)) {E : ℕ} (he : 0 < E)
    (F : Finset k) {J : ℕ} (budget : F.card ≤ J) :
    ∃ x : k, x ∉ F ∧ RatFunc.C x ∈ opSet w (requestBound A π ε n H J M E) ∧
      (∀ v, placeNorm (.inr (π v)) (x - u v) < ε v) ∧
      ∀ v, ‖(σ v).embedding x - t v‖ < (E:ℝ)⁻¹ := by
  obtain ⟨x,hx,est⟩ := approximation_list hn hw π inj u hh clear ε (requestedDepth π H ε)
    (fun v => accuracy_pos _ _ _) (fun v => width_small (π v) hh (pos v)) σ distinct t size he J
  obtain ⟨j,hj,good⟩ := avoid_of_inj hx F budget
  exact ⟨x j,good,est j hj⟩

#print axioms approximation_list
#print axioms quantitative_weak
end ConcreteF.CRT
