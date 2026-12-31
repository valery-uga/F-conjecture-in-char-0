import CRTLatticeBasis

/-!
# The finite part of a cell in the lattice of S-integers

No approximation outside the selected finite places is needed. Clear a
common denominator of the targets, and impose additional zero congruences at
the other primes where the denominator can affect integrality.
-/
open scoped Classical NumberField NNReal
open NumberField RationalSections
open RationalSections.Localization (PrimeOf placeNorm)
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
attribute [local irreducible] ConcreteF.dimD

abbrev Place := PrimeOf Ground
abbrev valAt (v : Place) := placeNorm (.inr v)

def IntegralAway (P : Finset Place) (x : Ground) :=
  ∀ v, v ∉ P → valAt v x ≤ 1

/-- The positive integer M is a unit away from P. -/
def Suitable (P : Finset Place) (M : ℕ) :=
  ∀ v, v ∉ P → valAt v M = 1

theorem pos_nat (v : Place) {M : ℕ} (hm : 0 < M) : 0 < valAt v M :=
  (valAt v).pos_iff.mpr (Nat.cast_ne_zero.mpr hm.ne')

theorem le_nat (v : Place) (M : ℕ) : valAt v M ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_natCast_le_one Ground v M

theorem add_cap (v : Place) {x y : Ground} {d : ℝ}
    (hx : valAt v x ≤ d) (hy : valAt v y ≤ d) :
    valAt v (x+y) ≤ d :=
  (NumberField.HeightOneSpectrum.adicAbv_add_le_max Ground v x y).trans (max_le hx hy)

theorem sub_cap (v : Place) {x y : Ground} {d : ℝ}
    (hx : valAt v x ≤ d) (hy : valAt v y ≤ d) :
    valAt v (x-y) ≤ d := by
  rw [sub_eq_add_neg]
  exact add_cap _ hx (by rw [map_neg_eq_map]; exact hy)

theorem IntegralAway.add {P : Finset Place} {x y : Ground}
    (h : IntegralAway P x) (g : IntegralAway P y) : IntegralAway P (x+y) :=
  fun v hv => add_cap v (h v hv) (g v hv)

theorem IntegralAway.sub {P : Finset Place} {x y : Ground}
    (h : IntegralAway P x) (g : IntegralAway P y) : IntegralAway P (x-y) :=
  fun v hv => sub_cap v (h v hv) (g v hv)

theorem integral_everywhere (x : Ground) (h : ∀ v, valAt v x ≤ 1) :
    ∃ a : 𝓞 Ground, algebraMap (𝓞 Ground) Ground a = x := by
  refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one Ground x ?_
  intro v
  have le := h v
  change NumberField.HeightOneSpectrum.adicAbv Ground v x ≤ 1 at le
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at le
  exact (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp
    ((NNReal.coe_le_coe).mp le)

theorem nat_one (v : Place) {H : ℕ} (hh : 0 < H)
    (out : v ∉ primeList Ground (H^dimD)) : valAt v H = 1 := by
  have nh : (H : 𝓞 Ground) ∉ v.asIdeal := by
    intro he
    have dv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr he)
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,ground_dim] at dv
    exact out (mem_primeList.mpr (Nat.le_of_dvd (pow_pos hh _) dv))
  have h := (norm_one_iff v _).mpr nh
  rw [map_natCast] at h
  exact h

private theorem clear_targets (P : Finset Place) (y : ↥P → Ground) :
    ∃ H : ℕ, 0 < H ∧ ∀ v, ∃ a : 𝓞 Ground, algebraMap (𝓞 Ground) Ground a = (H:Ground)*y v := by
  have ht : 0 < 3*primeP := Nat.mul_pos (by decide) primeP_prime.pos
  let _ : NeZero (3*primeP) := ⟨ht.ne'⟩
  let _ : NeZero ((3*primeP:ℕ):ℚ) := ⟨Nat.cast_ne_zero.mpr ht.ne'⟩
  let _ : IsCyclotomicExtension {3*primeP} ℚ Ground :=
    CyclotomicField.isCyclotomicExtension (3*primeP) ℚ
  exact ⟨_,targetDen_pos _ _,targetDen_clears omegaK_primitive y⟩

theorem finite_cover (P : Finset Place) {M : ℕ} (hm : 0 < M) (y : ↥P → Ground) :
    ∃ x : Ground, IntegralAway P x ∧ ∀ v : ↥P, valAt v.val (y v - x) ≤ valAt v.val M := by
  obtain ⟨H,hh,clear⟩ := clear_targets P y
  choose a ha using clear
  let S := P ∪ primeList Ground (H^dimD)
  let g (v : Place) : 𝓞 Ground := if hv : v ∈ P then a ⟨v,hv⟩ else 0
  let m (v : ↥S) := accuracy v.val H (valAt v.val M)
  obtain ⟨b,hb⟩ := reduction_surjective (fun v : ↥S => v.val) m Subtype.val_injective
    (fun v => red v.val (m v) (g v.val))
  let x := algebraMap (𝓞 Ground) Ground b / H
  have hb' (v : Place) (hv : v ∈ S) :
      valAt v (algebraMap (𝓞 Ground) Ground (g v) - algebraMap (𝓞 Ground) Ground b) ≤
      valAt v M * valAt v H := by
    have m' := (norm_le_iff_red v (m ⟨v,hv⟩) (g v) b).mpr
      (show red v (m ⟨v,hv⟩) (g v) = red v (m ⟨v,hv⟩) b from (congrFun hb ⟨v,hv⟩).symm)
    exact m'.trans (width_small v hh (pos_nat v hm)).le
  refine ⟨x,?_,?_⟩
  · intro v hv
    by_cases h : v ∈ S
    · have step := hb' v h
      simp only [g,dif_neg hv,map_zero,zero_sub,map_neg_eq_map] at step
      unfold x
      rw [map_div₀]
      exact ((div_le_iff₀ (pos_nat v hh)).mpr step).trans (le_nat v M)
    · have unit := nat_one v hh (fun hn => h (Finset.mem_union_right _ hn))
      unfold x
      rw [map_div₀,unit,div_one]
      exact norm_integer v b
  intro v
  have step := hb' v.val (Finset.mem_union_left _ v.property)
  have e : algebraMap (𝓞 Ground) Ground (g v.val) - algebraMap (𝓞 Ground) Ground b =
      (y v - x) * H := by
    rw [show g v.val = a v from dif_pos v.property, ha v,sub_mul]
    unfold x
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hh.ne'),mul_comm (y v)]
  rw [e,map_mul] at step
  exact le_of_mul_le_mul_right step (pos_nat _ hh)

theorem finite_unique (P : Finset Place) {M : ℕ} (hm : 0 < M) (suit : Suitable P M)
    {x y : Ground} (hx : IntegralAway P x) (hy : IntegralAway P y)
    (close : ∀ v : ↥P, valAt v.val (x-y) ≤ valAt v.val M) :
    ∃ a : 𝓞 Ground, x - y = (M:Ground) * algebraMap (𝓞 Ground) Ground a := by
  have h (v : Place) : valAt v ((x-y) / M) ≤ 1 := by
    rw [map_div₀,div_le_iff₀ (pos_nat v hm),one_mul]
    by_cases hv : v ∈ P
    · exact close ⟨v,hv⟩
    rw [suit v hv]
    exact hx.sub hy v hv
  obtain ⟨a,ha⟩ := integral_everywhere _ h
  exact ⟨a,by rw [ha,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]⟩

#print axioms finite_cover
#print axioms finite_unique
end ConcreteF.CRT.Lattice
