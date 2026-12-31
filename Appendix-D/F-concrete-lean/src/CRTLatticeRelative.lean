import CRTLatticeBounds

/-!
# Common scales for all relative-error tests on one lattice grid point

Approximate each coordinate of the inverse idele, including the extra
archimedean denominator, by a separate unit of the field. All these units
are fixed before the sample or its target is chosen.
-/
open scoped Classical NumberField
open NumberField RationalSections
open RationalSections.Localization (AllPlaces placeNorm placeMap norm_placeMap)
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1300000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {N : ℕ} {δ : ℝ}

private theorem relative_error {K : Type*} [NormedField K] {s a x b : K}
    (top : δ ≤ 1) (nz : s ≠ 0)
    (u : ‖a / s - 1‖ ≤ δ/3) (v : ‖s*x / b - 1‖ ≤ δ/3) :
    ‖a*x / b - 1‖ ≤ δ := by
  have bound : ‖s*x / b‖ ≤ 2 := by
    have h := norm_sub_norm_le (s*x/b) 1
    rw [norm_one] at h
    linarith only [v,h,top]
  have identity : a*x/b-1 = (a/s-1)*(s*x/b)+(s*x/b-1) := by
    rw [sub_mul,one_mul,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ nz]
    ring
  rw [identity]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (mul_le_mul u bound (norm_nonneg _) ((norm_nonneg _).trans u)) v).trans_eq
    (by ring)

theorem idele_arch_ne (h : Idele P) (v : InfinitePlace Ground) : h.val.1 v ≠ 0 := by
  have eq : h.val.1 v * (h⁻¹).val.1 v = 1 :=
    congrArg (fun z : Space P => z.1 v) (Units.mul_inv h)
  intro e
  rw [e,zero_mul] at eq
  exact zero_ne_one eq

theorem idele_finite_ne (h : Idele P) (v : ↥P) : h.val.2 v ≠ 0 := by
  have eq : h.val.2 v * (h⁻¹).val.2 v = 1 :=
    congrArg (fun z : Space P => z.2 v) (Units.mul_inv h)
  intro e
  rw [e,zero_mul] at eq
  exact zero_ne_one eq

theorem relative_scales (S : Finset (AllPlaces Ground)) (sub : ∀ v, Sum.inr v ∈ S → v ∈ P)
    (hn : 0 < N) (h : Idele P) (hd : 0 < δ) (top : δ ≤ 1) :
    ∃ u : ↥S → Groundˣ, ∀ (x : Ground) (b : ↥S → Ground),
    (∀ v (hv : Sum.inl v ∈ S),
      ‖(j N h x).1 v / v.embedding (b ⟨_,hv⟩) - 1‖ ≤ δ/3) →
    (∀ v (hv : Sum.inr v ∈ S),
      ‖(j N h x).2 ⟨v,sub v hv⟩ / placeMap (.inr v) (b ⟨_,hv⟩) - 1‖ ≤ δ/3) →
    ∀ v : ↥S, placeNorm v.val ((u v).val * x / b v - 1) ≤ δ := by
  have pos : 0 < δ/3 := by positivity
  have nz (v : InfinitePlace Ground) : (h⁻¹).val.1 v / (N:ℂ) ≠ 0 :=
    div_ne_zero (idele_arch_ne h⁻¹ v) (Nat.cast_ne_zero.mpr hn.ne')
  choose u hu using (fun v => approx_complex v (nz v) pos)
  choose z hz using (fun v : ↥P => approx_finite v.val (idele_finite_ne h⁻¹ v) pos)
  let U : ↥S → Groundˣ
    | ⟨.inl v,_⟩ => u v
    | ⟨.inr v,hv⟩ => z ⟨v,sub v hv⟩
  refine ⟨U,?_⟩
  rintro x b arch fin ⟨v|v,hv⟩
  · have er := arch v hv
    rw [j_apply,scale_mul,Prod.fst_mul,Pi.mul_apply,diagonal_arch,
      ← mul_div_assoc,← div_mul_eq_mul_div] at er
    have ok := relative_error top (nz v) (hu v) er
    rw [← map_mul,← map_div₀,← map_one v.embedding,← map_sub,
      InfinitePlace.norm_embedding_eq] at ok
    exact ok
  have er := fin v hv
  rw [j_apply,scale_mul,Prod.snd_mul,Pi.mul_apply,diagonal_finite] at er
  let i : ↥P := ⟨v,sub v hv⟩
  have ok := relative_error top (idele_finite_ne h⁻¹ i) (hz i) er
  rw [← map_mul,← map_div₀,← map_one (placeMap (.inr v)),← map_sub,norm_placeMap] at ok
  exact ok

#print axioms relative_scales
end ConcreteF.CRT.Lattice
