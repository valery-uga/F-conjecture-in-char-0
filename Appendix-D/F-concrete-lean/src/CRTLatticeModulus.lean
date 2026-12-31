import CRTLatticeMeasure

/-!
# Saturation and the explicit cell dimensions

Closing under rational residue characteristic ensures that the common
integer modulus is a unit away from the selected primes. We choose it
small enough at the finite places and then take the archimedean denominator
so large that the rounding error is uniformly below the reciprocal precision.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1000000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

def Saturated (P : Finset Place) : Prop :=
  ∀ v ∈ P, ∀ u : Place, charAt u = charAt v → u ∈ P

theorem residue_char_le (v : Place) : charAt v ≤ Ideal.absNorm v.asIdeal := by
  apply (charAt_le_card v).trans
  rw [← Nat.card_eq_fintype_card,Ideal.absNorm_apply]
  exact le_rfl

theorem norm_above (v : Place) :
    Ideal.absNorm v.asIdeal ≤ charAt v ^ dimD := by
  have d := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr (charAt_mem v))
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank,ground_dim] at d
  exact Nat.le_of_dvd (pow_pos (charAt_pos _) _) d

def below (Q : ℕ) : Finset Place :=
  (primeList Ground (Q ^ dimD)).filter (fun v => charAt v ≤ Q)

theorem mem_below (Q : ℕ) (v : Place) : v ∈ below Q ↔ charAt v ≤ Q := by
  rw [below,Finset.mem_filter,mem_primeList]
  exact ⟨fun h => h.2,fun h => ⟨(norm_above v).trans (Nat.pow_le_pow_left h _),h⟩⟩

theorem below_saturated (Q : ℕ) : Saturated (below Q) := by
  intro v hv u eq
  rw [mem_below,eq]
  exact (mem_below Q v).mp hv

theorem below_extends {Q : ℕ} {v : Place} (hv : Ideal.absNorm v.asIdeal ≤ Q) :
    v ∈ below Q :=
  (mem_below Q v).mpr ((residue_char_le v).trans hv)

theorem below_bound (Q : ℕ) (v : Place) (hv : v ∈ below Q) :
    Ideal.absNorm v.asIdeal ≤ Q ^ dimD :=
  (norm_above v).trans (Nat.pow_le_pow_left ((mem_below Q v).mp hv) _)

variable {P : Finset Place} {e Q t : ℕ}

theorem char_unit (v u : Place) (h : charAt u ≠ charAt v) :
    valAt u (charAt v) = 1 := by
  have hm : (charAt v : 𝓞 Ground) ∉ u.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast]
    intro z
    have dv : charAt u ∣ charAt v := (ringChar.spec (res u) _).mp z
    exact h (((charAt_prime v).dvd_iff_eq (charAt_prime u).ne_one).mp dv).symm
  have hz := (norm_one_iff u _).mpr hm
  rw [map_natCast] at hz
  exact hz

def mesh (P : Finset Place) (e : ℕ) :=
  modulus (fun v : ↥P => v.val) (fun _ => e)

def denominator (P : Finset Place) (e : ℕ) := dimD * mesh P e * e + 1

theorem mesh_pos (P : Finset Place) (e : ℕ) : 0 < mesh P e := modulus_pos _ _

theorem denominator_pos (P : Finset Place) (e : ℕ) : 0 < denominator P e := Nat.succ_pos _

theorem mesh_suitable (sat : Saturated P) (e : ℕ) : Suitable P (mesh P e) := by
  intro u hu
  rw [mesh,modulus,Nat.cast_prod,map_prod]
  refine Finset.prod_eq_one fun v _ => ?_
  have neq : charAt u ≠ charAt v.val := fun h => hu (sat _ v.property u h)
  rw [Nat.cast_pow,map_pow,char_unit _ _ neq,one_pow]

theorem mesh_width (e : ℕ) (v : ↥P) : valAt v.val (mesh P e) ≤ width v.val e := by
  have mem : (mesh P e : 𝓞 Ground) ∈ v.val.asIdeal ^ e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast]
    exact modulus_zero_at (fun v : ↥P => v.val) (fun _ => e) v
  have result := (norm_le_iff_mem _ _ _).mpr mem
  rw [map_natCast] at result
  exact result

theorem mesh_finite (he : 0 < e) (v : ↥P) : valAt v.val (mesh P e) < (e:ℝ)⁻¹ := by
  have h : e < Ideal.absNorm v.val.asIdeal ^ e :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left
      (NumberField.HeightOneSpectrum.one_lt_absNorm v.val) e)
  have hp : 0 < (e:ℝ) := Nat.cast_pos.mpr he
  have h' : (e:ℝ) < (Ideal.absNorm v.val.asIdeal : ℝ)^e := by exact_mod_cast h
  exact (mesh_width e v).trans_lt ((inv_lt_inv₀ (hp.trans h') hp).mpr h')

theorem mesh_arch (P : Finset Place) (he : 0 < e) :
    (dimD:ℝ) * ((mesh P e:ℝ) / denominator P e) < (e:ℝ)⁻¹ := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (denominator_pos P e)
  rw [mul_div_assoc',div_lt_iff₀ hp,← div_eq_inv_mul, lt_div_iff₀ (Nat.cast_pos.mpr he)]
  exact_mod_cast Nat.lt_succ_self (dimD*mesh P e*e)

theorem mesh_bound (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ Q) (e : ℕ) :
    mesh P e ≤ (Q.factorial ^ dimD)^e := by
  have h := modulus_power_le (fun v : ↥P => v.val) Subtype.val_injective
    (fun v => cap v.val v.property) e
  rw [ground_dim] at h
  exact h

theorem mesh_budget (ht : primeP ≤ t) (hq : Q ≤ ExplicitCurve.P t) (ep : e ≤ ExplicitCurve.P t) :
    (∀ v ∈ below Q, Ideal.absNorm v.asIdeal ≤ E t) ∧
    mesh (below Q) e ≤ E t ∧ denominator (below Q) e ≤ E t := by
  have large : 100 ≤ t := (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans ht)
  have lo : 2 ≤ t := (by decide : 2 ≤ 100).trans large
  have nv := Within.single lo hq
  have pd := dimWithin ht
  have q := nv.pow pd
  have m := ((q.factorial.pow pd).pow (Within.single lo ep)).weaken
    (mesh_bound (below_bound Q) e)
  have d := ((pd.mul m).mul (Within.single lo ep)).add
    (Within.start lo ((by decide : 1 ≤ 2).trans lo))
  exact ⟨fun v hv => (below_bound Q v hv).trans (q.pay ((by decide : 3 ≤ 100).trans large)),
    m.pay (Nat.le_trans (by decide) large),d.pay (Nat.le_trans (by decide) large)⟩

#print axioms mesh_suitable
#print axioms mesh_budget
end ConcreteF.CRT.Lattice
