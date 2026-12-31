import LoneDilateSet
import VecBasicMix

/-!
# Boundary estimates in the table norm

Only the difference between two finite sets of positions enters the
drift estimate. Their intersection cancels before applying the norm.
-/
open Finset
open scoped Classical
open ConcreteF.TriEnergy ConcreteF.Motions
noncomputable section
namespace ConcreteF.TwoCenter.Star

variable {k : Type*} [Field k] (T : Table k) {f : T.Point → ℝ}
    {F : Finset (Posn k)} {u : ℕ}

def average (F : Finset (Posn k)) (f : T.Point → ℝ) :=
  (F.card : ℝ)⁻¹ • ∑ g ∈ F, shift T g f

theorem average_finite (F : Finset (Posn k)) (hf : FiniteVec T f) :
    FiniteVec T (average T F f) :=
  (finiteVec_sum T F (f := fun g => shift T g f) (fun g => hf.shift g)).smul _

theorem average_apply (F : Finset (Posn k)) (f : T.Point → ℝ) (i : T.Point) :
    average T F f i = (F.card : ℝ)⁻¹ * ∑ g ∈ F, f (T.act g⁻¹ i) := by
  simp only [average,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,shift]

theorem average_value (hF : F.Nonempty) (i : T.Point) {b : ℝ}
    (h : ∀ g ∈ F, f (T.act g⁻¹ i) = b) : average T F f i = b := by
  have n : (F.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hF).ne'
  rw [average_apply,sum_congr rfl h,sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ n]

theorem average_range (hF : F.Nonempty) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (i : T.Point) :
    0 ≤ average T F f i ∧ average T F f i ≤ 1 := by
  have n : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr hF
  rw [average_apply]
  constructor
  · exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => (hf _).1))
  rw [inv_mul_le_iff₀ n,mul_one]
  exact (sum_le_sum (fun _ _ => (hf _).2)).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_one])

theorem sum_shift_le (F : Finset (Posn k)) (hf : FiniteVec T f) (hn : rootNorm T f ≤ 1) :
    rootNorm T (∑ g ∈ F, shift T g f) ≤ F.card := by
  refine (rootNorm_sum_le T _ (f := fun g => shift T g f) (fun g => hf.shift g)).trans ?_
  simp only [rootNorm_shift,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hn

theorem average_norm (hF : F.Nonempty) (hf : FiniteVec T f) (hn : rootNorm T f ≤ 1) :
    rootNorm T (average T F f) ≤ 1 := by
  have n : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr hF
  rw [average,rootNorm_smul,abs_of_pos (inv_pos.mpr n),inv_mul_le_iff₀ n,mul_one]
  exact sum_shift_le T F hf hn

theorem average_drift (hF : F.Nonempty) (hf : FiniteVec T f) (hn : rootNorm T f ≤ 1)
    (hu : 0 < u) (g : Posn k) (small : 2*u*excess F g ≤ F.card) :
    rootNorm T (shift T g (average T F f) - average T F f) ≤ (u:ℝ)⁻¹ := by
  let V := F.image (fun h => g*h)
  let W := fun h => shift T h f
  have count : V.card = F.card := card_image_of_injective _ (Equiv.mulLeft g).injective
  have exits : (V \ F).card = excess F g := by
    symm
    apply card_bij (fun x _ => g*x)
    · intro x h
      obtain ⟨hx,hn⟩ := mem_filter.mp h
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ hx,hn⟩
    · exact fun _ _ _ _ h => mul_left_cancel h
    intro x hx
    obtain ⟨h,hn⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact ⟨y,mem_filter.mpr ⟨hy,hn⟩,rfl⟩
  have eq : shift T g (∑ h ∈ F, W h) = ∑ h ∈ V, W h := by
    unfold V W
    rw [sum_image]
    · simp only [shift_mul]
      ext i
      simp only [shift,Finset.sum_apply]
    exact (Equiv.mulLeft g).injective.injOn
  have cancel : (∑ h ∈ V, W h) - (∑ h ∈ F, W h) =
      (∑ h ∈ V \ F, W h) - (∑ h ∈ F \ V, W h) := by
    rw [← sum_inter_add_sum_sdiff V F W,← sum_inter_add_sum_sdiff F V W,
      inter_comm V F, add_sub_add_left_eq_sub]
  have n : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr hF
  have m : 0 < (u:ℝ) := by exact_mod_cast hu
  change rootNorm T (shift T g ((F.card:ℝ)⁻¹ • ∑ h ∈ F, W h) -
    (F.card:ℝ)⁻¹ • ∑ h ∈ F, W h) ≤ _
  rw [shift_smul,eq,← smul_sub,cancel,rootNorm_smul,abs_of_pos (inv_pos.mpr n),
    inv_mul_le_iff₀ n,← div_eq_mul_inv,le_div_iff₀ m]
  have finite (h : Posn k) : FiniteVec T (W h) := hf.shift h
  have b := (rootNorm_sub_le T (finiteVec_sum T (V \ F) finite)
    (finiteVec_sum T (F \ V) finite)).trans
      (add_le_add (sum_shift_le T _ hf hn) (sum_shift_le T _ hf hn))
  apply (mul_le_mul_of_nonneg_right b m.le).trans
  rw [card_sdiff_comm count.symm,exits]
  have h : (2:ℝ)*u*excess F g ≤ F.card := by exact_mod_cast small
  linarith only [h]

#print axioms average_drift
#print axioms average_norm
end ConcreteF.TwoCenter.Star
