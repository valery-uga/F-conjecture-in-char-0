import VecClipCuts

/-!
# Size of the clipping and separation parameters

All precision estimates here are nonasymptotic and valid before the
list of places or its averaging support is generated. We use integer
inverse precision x ≥ 10^6. This yields polynomial allowances for the
two finite averaging depths needed by the cut estimates.
-/
open scoped Classical
noncomputable section
namespace ConcreteF.TriEnergy

variable {x : ℕ} {τ δ η ε a : ℝ}

theorem clip_ceiling_upper (hx : 128 ≤ x) (ht : (x : ℝ)⁻¹ ≤ τ)
    (hd : (x : ℝ)⁻¹ ≤ δ) (ha : 0 ≤ a) (atop : a ≤ x) :
    (⌈a/(δ*τ^2)⌉₊ : ℝ) ≤ (x : ℝ)^4 := by
  have pos : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have pd : 0 ≤ δ := le_trans (by positivity) hd
  rw [← Nat.cast_pow, Nat.cast_le,Nat.ceil_le,Nat.cast_pow]
  calc
    a/(δ*τ^2) ≤ a/((x:ℝ)⁻¹*((x:ℝ)⁻¹)^2) := by gcongr
    _ = a*(x:ℝ)^3 := by field_simp
    _ ≤ (x:ℝ)*(x:ℝ)^3 := mul_le_mul_of_nonneg_right atop (by positivity)
    _ = _ := by ring

theorem clip_ratio_lower (hx : 256 ≤ x) (ht : (x : ℝ)⁻¹ ≤ τ)
    (hd : (x : ℝ)⁻¹ ≤ δ) {L : ℝ} (hL : 0 ≤ L) (le : L ≤ (x:ℝ)^4)
    (ha : 0 < a) (a2 : a ≤ 128) :
    ((x:ℝ)^8)⁻¹ ≤ δ*τ^2/(a*(1+L)) := by
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have x1 : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have pd : 0 ≤ δ := le_trans (by positivity) hd
  have hi : a * (1+L) ≤ (x:ℝ)^5 := by
    calc
      _ ≤ 128*((x:ℝ)^4+(x:ℝ)^4) :=
        mul_le_mul a2 (add_le_add (one_le_pow₀ x1) le) (by positivity) (by norm_num)
      _ = 256*(x:ℝ)^4 := by ring
      _ ≤ (x:ℝ)*(x:ℝ)^4 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (by positivity)
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity : 0 < a*(1+L))]
  calc
    _ ≤ ((x:ℝ)^8)⁻¹ * (x:ℝ)^5 := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = (x:ℝ)⁻¹ * ((x:ℝ)⁻¹)^2 := by field_simp
    _ ≤ δ*τ^2 := by gcongr

theorem sep_error_lower (hx : 256 ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ)
    (hd : (x:ℝ)⁻¹ ≤ δ) (he : (x:ℝ)⁻¹ ≤ ε) :
    ((x:ℝ)^8)⁻¹ ≤ separationError τ δ ε := by
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have x1 : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have lu : separationL τ δ ≤ (x:ℝ)^4 :=
    clip_ceiling_upper (by omega) ht hd (by norm_num) (by exact_mod_cast (by omega : 16 ≤ x))
  apply le_min
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    apply le_trans _ he
    have hi : (4:ℝ) ≤ (x:ℝ)^7 :=
      (show (4:ℝ) ≤ x by exact_mod_cast (by omega : 4 ≤ x)).trans (le_self_pow₀ x1 (by decide))
    calc
      _ ≤ ((x:ℝ)^8)⁻¹ * (x:ℝ)^7 := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by field_simp
  · exact clip_ratio_lower hx ht hd (Nat.cast_nonneg _) lu (by norm_num) (by norm_num)

theorem sep_levels_le (hx : 256 ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ)
    (hd : (x:ℝ)⁻¹ ≤ δ) (he : (x:ℝ)⁻¹ ≤ ε) :
    Tree.levels (separationError τ δ ε/2) ≤ x^17 := by
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have x1 : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have h := sep_error_lower hx ht hd he
  have p : 0 < separationError τ δ ε := lt_of_lt_of_le (by positivity) h
  have b : (((separationError τ δ ε/2)^2)⁻¹ : ℝ) ≤ 4*(x:ℝ)^16 := by
    calc
      _ ≤ ((((x:ℝ)^8)⁻¹/2)^2)⁻¹ := by gcongr
      _ = _ := by field_simp; ring
  rw [← Nat.cast_le (α := ℝ),Tree.levels,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  calc
    _ ≤ 4*(x:ℝ)^16+1 := add_le_add ((Nat.floor_le (by positivity)).trans b) le_rfl
    _ ≤ 4*(x:ℝ)^16+(x:ℝ)^16 := add_le_add le_rfl (one_le_pow₀ x1)
    _ = 5*(x:ℝ)^16 := by ring
    _ ≤ (x:ℝ)*(x:ℝ)^16 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : 5 ≤ x)) (by positivity)
    _ = _ := by ring

namespace Signed

theorem clip_size_le_pow (hx : 10^6 ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ)
    (hd : (x:ℝ)⁻¹ ≤ δ) : clipSize τ δ ≤ (x:ℝ)^4 :=
  clip_ceiling_upper (by omega) ht hd (by norm_num) (by exact_mod_cast (by omega : 64 ≤ x))

theorem clip_size_pos (hx : 10^6 ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ)
    (hd : (x:ℝ)⁻¹ ≤ δ) : 0 < clipSize τ δ := by
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have pt := lt_of_lt_of_le (by positivity : (0:ℝ) < (x:ℝ)⁻¹) ht
  have pd := lt_of_lt_of_le (by positivity : (0:ℝ) < (x:ℝ)⁻¹) hd
  exact lt_of_lt_of_le (by positivity) (Nat.le_ceil (64/(δ*τ^2)))

theorem level_lower (hx : 10^6 ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ)
    (hd : (x:ℝ)⁻¹ ≤ δ) : ((x:ℝ)^6)⁻¹ ≤ level τ δ := by
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have lo := clip_size_pos hx ht hd
  have hi := clip_size_le_pow hx ht hd
  rw [level,beta,le_div_iff₀ (by norm_num : (0:ℝ) < 32),
    le_div_iff₀ (by positivity : 0 < 2*clipSize τ δ)]
  apply le_trans _ ht
  have h64 : (64:ℝ) ≤ x := by exact_mod_cast (by omega : 64 ≤ x)
  calc
    _ = ((x:ℝ)^6)⁻¹ * 64 * clipSize τ δ := by ring
    _ ≤ ((x:ℝ)^6)⁻¹ * (x:ℝ) * (x:ℝ)^4 := by gcongr
    _ = _ := by field_simp

theorem cut_input_lower (hx : 10^6 ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ)
    (hd : (x:ℝ)⁻¹ ≤ δ) (he : (x:ℝ)⁻¹ ≤ ε) :
    ((x^6:ℕ):ℝ)⁻¹ ≤ level τ δ ∧ ((x^6:ℕ):ℝ)⁻¹ ≤ δ/10^6 ∧
    ((x^6:ℕ):ℝ)⁻¹ ≤ ε := by
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have x1 : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  rw [Nat.cast_pow]
  refine ⟨level_lower hx ht hd,?_,(inv_anti₀ xp (le_self_pow₀ x1 (by decide))).trans he⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10^6)]
  apply le_trans _ hd
  have hi : (10:ℝ)^6 ≤ (x:ℝ)^5 :=
    (show (10:ℝ)^6 ≤ x by exact_mod_cast hx).trans (le_self_pow₀ x1 (by decide))
  exact (mul_le_mul_of_nonneg_left hi (show 0 ≤ ((x:ℝ)^6)⁻¹ by positivity)).trans_eq
    (by field_simp)

theorem cut_error_lower (hx : 10^6 ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ)
    (hd : (x:ℝ)⁻¹ ≤ δ) (he : (x:ℝ)⁻¹ ≤ ε) :
    ((x:ℝ)^48)⁻¹ ≤ separationError (level τ δ) (δ/10^6) ε := by
  obtain ⟨a,b,c⟩ := cut_input_lower hx ht hd he
  have bx : 256 ≤ x^6 := (show 256 ≤ x by omega).trans (Nat.le_self_pow (by decide) _)
  simpa only [Nat.cast_pow,← pow_mul,show 6*8=48 by decide] using
    sep_error_lower bx a b c

theorem levels_le_pow (hx : 10^6 ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ)
    (hd : (x:ℝ)⁻¹ ≤ δ) (he : (x:ℝ)⁻¹ ≤ ε) :
    Tree.levels (separationError (level τ δ) (δ/10^6) ε/2) ≤ x^102 := by
  obtain ⟨a,b,c⟩ := cut_input_lower hx ht hd he
  have bx : 256 ≤ x^6 := (show 256 ≤ x by omega).trans (Nat.le_self_pow (by decide) _)
  simpa only [← pow_mul,show 6*17=102 by decide] using sep_levels_le bx a b c

theorem tolerance_lower (hx : 10^6 ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ)
    (hd : (x:ℝ)⁻¹ ≤ δ) (he : (x:ℝ)⁻¹ ≤ ε) (hz : (x:ℝ)⁻¹ ≤ η) :
    ((x:ℝ)^51)⁻¹ ≤ tolerance τ δ (separationError (level τ δ) (δ/10^6) ε) η := by
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have x1 : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hu := cut_error_lower hx ht hd he
  have up : 0 ≤ separationError (level τ δ) (δ/10^6) ε := le_trans (by positivity) hu
  have tp : 0 ≤ τ := le_trans (by positivity) ht
  have dp : 0 ≤ δ := le_trans (by positivity) hd
  unfold tolerance
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · rw [one_div]
    apply inv_anti₀ (by norm_num)
    exact (show (10:ℝ) ≤ x by exact_mod_cast (by omega : 10 ≤ x)).trans (le_self_pow₀ x1 (by decide))
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20)]
    apply le_trans _ hz
    have hi : (20:ℝ) ≤ (x:ℝ)^50 :=
      (show (20:ℝ) ≤ x by exact_mod_cast (by omega : 20 ≤ x)).trans (le_self_pow₀ x1 (by decide))
    exact (mul_le_mul_of_nonneg_left hi
      (show 0 ≤ ((x:ℝ)^51)⁻¹ by positivity)).trans_eq (by field_simp)
  · apply le_trans _ (clip_ratio_lower (by omega : 256 ≤ x) ht hd
      (Nat.cast_nonneg _) (clip_size_le_pow hx ht hd) (by norm_num : (0:ℝ) < 128) le_rfl)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ x1 (by decide))
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10^5)]
    have cmp : (10:ℝ)^5 ≤ x := by exact_mod_cast (by omega : 10^5 ≤ x)
    calc
      _ ≤ ((x:ℝ)^51)⁻¹*(x:ℝ) := mul_le_mul_of_nonneg_left cmp (by positivity)
      _ = ((x:ℝ)^48)⁻¹ * (x:ℝ)⁻¹ * (x:ℝ)⁻¹ := by field_simp
      _ ≤ _ := by gcongr

theorem stages_le_pow (hx : 10^6 ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ)
    (hd : (x:ℝ)⁻¹ ≤ δ) (he : (x:ℝ)⁻¹ ≤ ε) (hz : (x:ℝ)⁻¹ ≤ η) :
    stages (tolerance τ δ (separationError (level τ δ) (δ/10^6) ε) η) ≤ x^103 := by
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have t := tolerance_lower hx ht hd he hz
  have p := lt_of_lt_of_le (by positivity : (0:ℝ) < ((x:ℝ)^51)⁻¹) t
  unfold stages
  rw [Nat.ceil_le,Nat.cast_pow]
  calc
    _ ≤ 4 / (((x:ℝ)^51)⁻¹)^2 := by gcongr
    _ = 4*(x:ℝ)^102 := by field_simp
    _ ≤ (x:ℝ) * (x:ℝ)^102 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : 4 ≤ x)) (by positivity)
    _ = _ := by ring

theorem precision_lower (hx : 10^6 ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ)
    (hd : (x:ℝ)⁻¹ ≤ δ) (he : (x:ℝ)⁻¹ ≤ ε) (hz : (x:ℝ)⁻¹ ≤ η) :
    ((x:ℝ)^103)⁻¹ ≤ precision τ δ (separationError (level τ δ) (δ/10^6) ε) η := by
  have xp : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have x1 : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have t := tolerance_lower hx ht hd he hz
  have b : ((x:ℝ)^6)⁻¹ ≤ beta τ δ := by
    have h := level_lower hx ht hd
    rw [level] at h
    linarith [show 0 < ((x:ℝ)^6)⁻¹ by positivity]
  have bp := lt_of_lt_of_le (by positivity : (0:ℝ) < ((x:ℝ)^6)⁻¹) b
  have dp := lt_of_lt_of_le (by positivity : (0:ℝ) < (x:ℝ)⁻¹) hd
  apply le_min
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<10)]
    have hi : (10:ℝ) ≤ (x:ℝ)^96 :=
      (show (10:ℝ) ≤ x by exact_mod_cast (by omega : 10 ≤ x)).trans (le_self_pow₀ x1 (by decide))
    calc
      _ ≤ ((x:ℝ)^103)⁻¹ * (x:ℝ)^96 := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = ((x:ℝ)^6)⁻¹ * (x:ℝ)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
    calc
      _ ≤ ((x:ℝ)^103)⁻¹ * (x:ℝ) := mul_le_mul_of_nonneg_left
        (by exact_mod_cast (by omega : 4 ≤ x)) (by positivity)
      _ = (((x:ℝ)^51)⁻¹)^2 := by field_simp
      _ ≤ _ := pow_le_pow_left₀ (by positivity) t _

#print axioms cut_error_lower
#print axioms levels_le_pow
#print axioms tolerance_lower
#print axioms stages_le_pow
#print axioms precision_lower
end Signed
end ConcreteF.TriEnergy
