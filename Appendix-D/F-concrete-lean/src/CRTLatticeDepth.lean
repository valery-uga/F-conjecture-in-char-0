import CRTLattice

/-!
# Uniform support bound for the rounded samples

If a lattice point x belongs to the rounding cell of a bounded target,
clearing by H=(t!)^t yields an algebraic integer, since at every selected
place the valuation of H absorbs the local bound. Its integral coordinates
have size at most H(t²+t). This argument becomes a depth bound on the
actual finite arithmetic set of the candidate.
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
attribute [local irreducible] ConcreteF.dimD

def Bounded (P : Finset Place) (t : ℕ) (z : Point P) :=
  (∀ i, |z.1 i| ≤ (t:ℝ)) ∧ ∀ v, valAt v.val (z.2 v) ≤ (t:ℝ)

def clearBy (t : ℕ) := t.factorial ^ t

def maxCoord (t : ℕ) := clearBy t * (t*t+t)

def cellDepth (t : ℕ) := maxCoord t + 2*dimD + 2 + clearBy t + 1

theorem clearBy_pos (t : ℕ) : 0 < clearBy t := pow_pos (Nat.factorial_pos _) _

theorem clearBy_small {v : Place} {t : ℕ} (cap : Ideal.absNorm v.asIdeal ≤ t) :
    valAt v (clearBy t) * t ≤ 1 := by
  have hl : valAt v (clearBy t) ≤ width v t := by
    have mem : (clearBy t : 𝓞 Ground) ∈ v.asIdeal ^ t := by
      rw [clearBy, Nat.cast_pow]
      exact Ideal.pow_mem_pow (factorial_mem v cap) _
    have hn := (norm_le_iff_mem v t _).mpr mem
    rw [map_natCast] at hn
    exact hn
  have lo : t ≤ (Ideal.absNorm v.asIdeal)^t := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (NumberField.HeightOneSpectrum.one_lt_absNorm v) _)
  have q : 0 < Ideal.absNorm v.asIdeal :=
    lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have up : (t : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ)^t := by exact_mod_cast lo
  refine (mul_le_mul hl up (Nat.cast_nonneg _) (width_pos _ _).le).trans_eq ?_
  exact inv_mul_cancel₀ (by positivity)

variable {P : Finset Place} {M N t : ℕ} {x : Ground} {z : Point P}

theorem label_bounded_finite (ht : 1 ≤ t) (h : Label P M N z x) (hz : Bounded P t z)
    (v : ↥P) : valAt v.val x ≤ (t:ℝ) := by
  have lo : (1:ℝ) ≤ t := by exact_mod_cast ht
  have eq : valAt v.val (z.2 v - x) ≤ valAt v.val M := h.2.2 v
  have close := sub_cap _ (hz.2 v) (eq.trans ((le_nat _ _).trans lo))
  rw [sub_sub_cancel] at close
  exact close

theorem label_integral (ht : 1 ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (h : Label P M N z x) (hz : Bounded P t z) :
    ∃ a : 𝓞 Ground, algebraMap (𝓞 Ground) Ground a = (clearBy t : Ground) * x := by
  apply integral_everywhere
  intro v
  rw [map_mul]
  by_cases hv : v ∈ P
  · have c := label_bounded_finite ht h hz ⟨v,hv⟩
    exact (mul_le_mul_of_nonneg_left c ((valAt v).nonneg _)).trans
      (clearBy_small (cap _ hv))
  · exact mul_le_one₀ (le_nat _ _) ((valAt v).nonneg _) (h.1 v hv)

theorem label_bounded_arch (hn : 0 < N) (m : M ≤ t) (n : N ≤ t)
    (h : Label P M N z x) (hz : Bounded P t z) (i : Fin dimD) :
    |coordinates x i| ≤ (t:ℝ)*t+t := by
  have ap : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have high : 0 ≤ z.1 i - coordinates x i / N := (h.2.1 i).1
  have low : z.1 i - coordinates x i / N < (M:ℝ)/N := (h.2.1 i).2
  have e : z.1 i - coordinates x i / N = ((N:ℝ)*z.1 i - coordinates x i)/N := by
    rw [sub_div,mul_div_cancel_left₀ _ ap.ne']
  rw [e,le_div_iff₀ ap,zero_mul] at high
  rw [e,div_lt_div_iff_of_pos_right ap] at low
  have tne := Nat.cast_nonneg (α := ℝ) t
  have prod : |(N:ℝ)*z.1 i| ≤ (t:ℝ)*t := by
    rw [abs_mul,abs_of_nonneg ap.le]
    exact mul_le_mul (Nat.cast_le.mpr n) (hz.1 i) (abs_nonneg _) tne
  have mle : (M:ℝ) ≤ t := Nat.cast_le.mpr m
  obtain ⟨l,r⟩ := abs_le.mp prod
  exact abs_le.mpr ⟨by linarith only [l,low,mle],by linarith only [r,high,tne]⟩

theorem label_short (ht : 1 ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (hn : 0 < N) (m : M ≤ t) (n : N ≤ t) (h : Label P M N z x) (hz : Bounded P t z) :
    RatFunc.C x ∈ opSet omegaK (cellDepth t) := by
  obtain ⟨a,ha⟩ := label_integral ht cap h hz
  have up (i : Fin dimD) :
      |coordinates (algebraMap (𝓞 Ground) Ground a) i| ≤ (maxCoord t : ℝ) := by
    rw [ha,coordinates_nat,abs_mul,abs_of_nonneg (Nat.cast_nonneg (clearBy t) : 0 ≤ (_ : ℝ)),
      maxCoord,Nat.cast_mul,Nat.cast_add,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (label_bounded_arch hn m n h hz i) (Nat.cast_nonneg _)
  have da := small_integer a (maxCoord t) up
  let d := maxCoord t + 2*dimD + 2 + clearBy t
  have num := opSet_mono omegaK (show maxCoord t+2*dimD+2 ≤ d from Nat.le_add_right _ _) da
  have den := opSet_mono omegaK (show clearBy t ≤ d from Nat.le_add_left _ _)
    (nat_depth omegaK (clearBy t))
  have val := opSet_div num den
  rw [ha,map_mul,map_natCast,mul_comm (clearBy t : RatFunc Ground) (RatFunc.C x),mul_div_cancel_right₀ _
    (Nat.cast_ne_zero.mpr (clearBy_pos t).ne')] at val
  exact val

theorem cellDepth_le_E (ht : primeP ≤ t) : cellDepth t ≤ E t := by
  have b : 100 ≤ t := (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans ht)
  have lo : 2 ≤ t := (by decide : 2 ≤ 100).trans b
  have z := Within.start lo (Nat.le_refl t)
  have two := Within.start lo lo
  have one := Within.start lo ((by decide : 1 ≤ 2).trans lo)
  have h := z.factorial.pow z
  have a := h.mul ((z.mul z).add z)
  have d := (two.mul (Within.start lo ((Nat.sub_le primeP 1).trans ht)))
  have final := (((a.add (two.mul d)).add two).add h).add one
  unfold cellDepth maxCoord clearBy
  rw [show dimD = 2 * (primeP - 1) from by unfold dimD; rfl]
  exact final.pay (Nat.le_trans (by decide) b)

/-- Uniform support for every rounded label from every bounded target. -/
theorem round_short (ht : primeP ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (hm : 0 < M) (hn : 0 < N) (m : M ≤ t) (n : N ≤ t) (hz : Bounded P t z) :
    RatFunc.C (round P hm hn z) ∈ opSet omegaK (E t) :=
  opSet_mono _ (cellDepth_le_E ht)
    (label_short (primeP_prime.one_lt.le.trans ht) cap hn m n (round_spec P hm hn z) hz)

#print axioms cellDepth_le_E
#print axioms round_short
end ConcreteF.CRT.Lattice
