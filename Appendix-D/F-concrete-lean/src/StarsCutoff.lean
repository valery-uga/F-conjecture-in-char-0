import StarsTheorem
import VecClipDisjointDefs

/-!
# Restricting an arbitrary witness to accessible positions

Average K nested expansions of the core. Every tested shift and its
inverse move each expansion inside its successor. Hence the resulting
cutoff equals one on the core and has sup-norm drift at most 1/K.
Multiplying by it converts an arbitrary finite witness into one
supported on the expansion used by the direct row estimate.
-/

open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open Finset
noncomputable section
namespace ConcreteF.Row

variable {k : Type*} [Field k] (T : Table k) {w : k} {b n K : ℕ} {g : Posn k}

def stepDepth (b : ℕ) := b+b+12

def levels (w : k) (b : ℕ) (i : T.Point) (n : ℕ) :=
  flag (i.1 ∈ T.expand w (n * stepDepth b))

def cutoff (w : k) (b K : ℕ) (i : T.Point) :=
  (∑ n ∈ range K, levels T w b i n) / (K:ℝ)

theorem core_subset_expand (w : k) (d : ℕ) : T.core ⊆ T.expand w d :=
  fun g hg => mem_image₂.mpr ⟨1, mem_pool.mpr (small.one _ _), g, hg,one_mul _⟩

theorem level_step {g : Posn k} (hg : small w (b+b+8) g) {z : Posn k}
    (hz : z ∈ T.expand w (n * stepDepth b)) :
    g*z ∈ T.expand w ((n+1)*stepDepth b) := by
  obtain ⟨a,ha,f,hf,eq⟩ := mem_image₂.mp hz
  have h := hg.mul (mem_pool.mp ha)
  have e : b+b+8 + n*stepDepth b + 4 ≤ (n+1)*stepDepth b := by
    rw [Nat.add_mul, one_mul]
    unfold stepDepth
    omega
  exact mem_image₂.mpr ⟨g*a,mem_pool.mpr (h.mono e),f,hf,by rw [mul_assoc,eq]⟩

theorem cutoff_unit (w : k) (b K : ℕ) (i : T.Point) :
    cutoff T w b K i ∈ Set.Icc (0:ℝ) 1 := by
  have max : (∑ n ∈ range K, levels T w b i n) ≤ (K:ℝ) := by
    refine (sum_le_sum (g := fun _ => 1) (fun _ _ => flag_le _)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_one]
  exact ⟨div_nonneg (sum_nonneg fun _ _ => flag_nn _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ max (Nat.cast_nonneg _)⟩

theorem cutoff_core (w : k) (b : ℕ) (hK : 0 < K) {i : T.Point} (hi : i.1 ∈ T.core) :
    cutoff T w b K i = 1 := by
  have h (n : ℕ) : levels T w b i n = 1 := flag_true (core_subset_expand T w _ hi)
  simp only [cutoff,h,sum_const,card_range,nsmul_eq_mul,mul_one,
    div_self (show (K:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hK.ne')]

theorem cutoff_support (w : k) (b K : ℕ) (i : T.Point)
    (hi : i.1 ∉ T.expand w (K * stepDepth b)) : cutoff T w b K i = 0 := by
  have h (n : ℕ) (hn : n ∈ range K) : levels T w b i n = 0 :=
    flag_false fun e => hi (expand_mono T w (Nat.mul_le_mul_right _ (mem_range.mp hn).le) e)
  rw [cutoff,sum_eq_zero h,zero_div]

theorem chain_le (F G : ℕ → ℝ) (K : ℕ)
    (le : ∀ i, F i ≤ G (i+1)) (lo : 0 ≤ G 0) (hi : G K ≤ 1) :
    (∑ i ∈ range K, F i) - (∑ i ∈ range K, G i) ≤ 1 := by
  rw [← sum_sub_distrib]
  refine (sum_le_sum (fun i _ => sub_le_sub (le i) (le_refl (G i)))).trans ?_
  rw [sum_range_sub]
  exact (sub_le_self _ lo).trans hi

theorem cutoff_drift (hg : small w b g) (K : ℕ) (i : T.Point) :
    |shift T g (cutoff T w b K) i - cutoff T w b K i| ≤ (K:ℝ)⁻¹ := by
  have fwd (n : ℕ) : levels T w b (T.act g⁻¹ i) n ≤ levels T w b i (n+1) := by
    apply flag_mono
    intro hx
    have h := level_step T (hg.mono (show b ≤ b+b+8 by omega)) hx
    change g*(g⁻¹*i.1) ∈ _ at h
    rwa [mul_inv_cancel_left] at h
  have rev (n : ℕ) : levels T w b i n ≤ levels T w b (T.act g⁻¹ i) (n+1) :=
    flag_mono (level_step T hg.inv)
  rw [shift,cutoff,cutoff,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg K : (0:ℝ) ≤ K),
    ← one_div (K:ℝ)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [abs_le]
  exact ⟨by linarith only [chain_le _ _ K rev (flag_nn _) (flag_le _)],
    chain_le _ _ K fwd (flag_nn _) (flag_le _)⟩

theorem cutoff_norm (w : k) (b K : ℕ) {f : T.Point → ℝ} (hf : FiniteVec T f) :
    rootNorm T (f * cutoff T w b K) ≤ rootNorm T f :=
  rootNorm_mul_bound T hf (fun i => by
    rw [abs_of_nonneg (cutoff_unit T w b K i).1]
    exact (cutoff_unit T w b K i).2)

theorem cutoff_shift (hg : small w b g) (K : ℕ)
    {f : T.Point → ℝ} (hf : FiniteVec T f) (hn : rootNorm T f ≤ 1) :
    rootNorm T (shift T g (f * cutoff T w b K) - f * cutoff T w b K) ≤
      rootNorm T (shift T g f - f) + (K:ℝ)⁻¹ := by
  let c := cutoff T w b K
  let V := f * (shift T g c - c)
  have fv : FiniteVec T V := hf.mul_right _
  have scaled : ∀ i, |V i| ≤ |((K:ℝ)⁻¹ • f) i| := by
    intro i
    simp only [V,c,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,abs_mul]
    rw [abs_of_nonneg (by positivity : 0 ≤ (K:ℝ)⁻¹),mul_comm ((K:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (cutoff_drift T hg K i) (abs_nonneg _)
  have u := rootNorm_mono T fv (hf.smul _) scaled
  rw [rootNorm_smul,abs_of_nonneg (by positivity : 0 ≤ (K:ℝ)⁻¹)] at u
  have err : rootNorm T V ≤ (K:ℝ)⁻¹ :=
    u.trans (mul_le_of_le_one_right (by positivity) hn)
  have fe := (hf.shift g).sub hf
  have v := rootNorm_mul_bound T fe (g := shift T g c) (by
    intro i
    exact (abs_of_nonneg (cutoff_unit T _ _ _ _).1).trans_le (cutoff_unit T _ _ _ _).2)
  have between := rootNorm_add_le T (fe.mul_right (shift T g c)) fv
  refine (le_of_eq ?_).trans (between.trans (add_le_add v err))
  apply congrArg (rootNorm T)
  change shift T g f * shift T g c - f * c = _ + f * (shift T g c - c)
  rw [sub_mul,mul_sub,sub_add_sub_cancel]

#print axioms cutoff_core
#print axioms cutoff_support
#print axioms cutoff_shift
end ConcreteF.Row
