import SpectralRelative

/-!
# Simultaneous local unit lifts at a fixed arithmetic depth

At the chosen coordinate the target is a given nonzero field element.
At every other coordinate it is one. Absolute weak approximation is
converted to relative error in both directions by the uniform scalar
bound for the reciprocals of bounded-depth elements.
-/
open scoped Classical BigOperators NumberField
open ConcreteF.Final ConcreteF.CRT ConcreteF.TriEnergy.Signed
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
open ExplicitCurve
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {d x n : ℕ} {S : Places}

def target (j : ↥S) (a : Groundˣ) (v : AllPlaces Ground) :=
  if j.val = v then a.val else (1 : Ground)

theorem target_ne (j : ↥S) (a : Groundˣ) (v : AllPlaces Ground) : target j a v ≠ 0 := by
  unfold target; split
  · exact a.ne_zero
  exact one_ne_zero

theorem target_small (j : ↥S) {a : Groundˣ} (h : RatFunc.C a.val ∈ opSet omegaK d)
    (v : AllPlaces Ground) : RatFunc.C (target j a v) ∈ opSet omegaK d := by
  unfold target; split
  · exact h
  rw [map_one]; exact opSet_one _ _

structure Lifts (S : Places) (d n depth : ℕ) (φ : ↥S → Groundˣ → Groundˣ) : Prop where
  small : ∀ j a, RatFunc.C a.val ∈ opSet omegaK d →
    RatFunc.C (φ j a).val ∈ opSet omegaK depth
  fwd : ∀ j a, RatFunc.C a.val ∈ opSet omegaK d → ∀ v ∈ S,
    placeNorm v ((φ j a).val / target j a v - 1) ≤ (n:ℝ)⁻¹
  back : ∀ j a, RatFunc.C a.val ∈ opSet omegaK d → ∀ v ∈ S,
    placeNorm v (target j a v / (φ j a).val - 1) ≤ (n:ℝ)⁻¹

def tolDenom (d n : ℕ) := (scalarBound (d+1)+1)*(2*n)

theorem tolDenom_le (hd : primeP ≤ d) (dx : d+1 ≤ x) (nx : n ≤ x) :
    tolDenom d n ≤ E x := by
  have base : 2 ≤ x := primeP_prime.two_le.trans (hd.trans ((Nat.le_succ _).trans dx))
  have m : 10 ≤ x := (show 10 ≤ 2^816 by decide +kernel).trans
    (primeP_large.le.trans (hd.trans ((Nat.le_succ _).trans dx)))
  exact (((scalarWithin (hd.trans (Nat.le_succ _)) dx).add
    (Within.start base (Nat.one_le_of_lt base))).mul
      ((Within.start base base).mul (Within.start base nx))).pay (by omega)

theorem relative_small (hd : primeP ≤ d) (hn : 0 < n)
    (v : AllPlaces Ground) {y a : Ground} (ha : a ≠ 0) (sm : RatFunc.C a ∈ opSet omegaK d)
    (app : placeNorm v (y-a) ≤ (tolDenom d n:ℝ)⁻¹) :
    placeNorm v (y / a - 1) ≤ (2*(n:ℝ))⁻¹ := by
  have h : RatFunc.C a⁻¹ ∈ opSet omegaK (d+1) := by rw [map_inv₀]; exact opSet_inv sm
  have p : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ctl := ground_at (hd.trans (Nat.le_succ _)) h v
  rw [show y/a-1 = (y-a)*a⁻¹ by field_simp, map_mul]
  refine (mul_le_mul app ctl ((placeNorm v).nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  rw [tolDenom,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  exact small_product le_rfl (Nat.cast_nonneg _) (mul_pos (by norm_num) p)

theorem choose_local (hd : primeP ≤ d) (dx : d+1 ≤ x)
    (hn : 0 < n) (nx : n ≤ x)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ ExplicitCurve.P x)
    (j : ↥S) (a : Groundˣ) :
    ∃ y : Groundˣ, RatFunc.C a.val ∈ opSet omegaK d →
      RatFunc.C y.val ∈ opSet omegaK (E (E x)) ∧
      ∀ v ∈ S, placeNorm v (y.val / target j a v - 1) ≤ (2*(n:ℝ))⁻¹ := by
  by_cases sa : RatFunc.C a.val ∈ opSet omegaK d
  · have ep : 0 < tolDenom d n := Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide) hn)
    have x1 : 1 ≤ x := hn.trans_le nx
    obtain ⟨y,ne,sm,approx⟩ := weak_step hd
      (((Nat.le_succ _).trans dx).trans (E.grows _)) ep
      ((tolDenom_le hd dx nx).trans (ExplicitCurve.P.grows _))
      S (fun v hv => (cap v hv).trans (ExplicitCurve.P.mono (E.grows _)))
      (target j a) (fun v _ => target_small j sa v)
      {0} (by rw [Finset.card_singleton]; exact (x1.trans (E.grows _)).trans (ExplicitCurve.P.grows _))
    have pn : y ≠ 0 := by simpa using ne
    exact ⟨Units.mk0 y pn,fun _ => ⟨sm,fun v hv =>
      relative_small hd hn v (target_ne _ _ _) (target_small j sa v) (approx v hv).le⟩⟩
  exact ⟨1,fun h => (sa h).elim⟩

theorem make_lifts (hd : primeP ≤ d) (dx : d+1 ≤ x)
    (hn : 0 < n) (nx : n ≤ x)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ ExplicitCurve.P x) :
    ∃ φ, Lifts S d n (E (E x)) φ := by
  choose φ hφ using choose_local hd dx hn nx cap
  have n1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have np : (0:ℝ) < n := by linarith
  have half : (2*(n:ℝ))⁻¹ ≤ 1/2 := by field_simp; linarith
  have up : 2*(2*(n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by field_simp
  have mono : (2*(n:ℝ))⁻¹ ≤ (n:ℝ)⁻¹ := inv_anti₀ np (by linarith)
  refine ⟨φ,fun j a h => (hφ j a h).1,fun j a h v hv =>
    ((hφ j a h).2 v hv).trans mono,fun j a h v hv => ?_⟩
  have p := relative_inverse (placeNorm v) half ((hφ j a h).2 v hv)
  rw [inv_div,up] at p
  exact p

#print axioms relative_small
#print axioms make_lifts

end ConcreteF.TriEnergy.Spectral
