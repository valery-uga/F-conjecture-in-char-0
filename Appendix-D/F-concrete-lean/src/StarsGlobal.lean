import StarsCutoff

/-!
# The finite translation exclusion, with support-independent tests

This version has the exact interface TranslationExclusion of the group
support calculus. Its bounds on test depths, required drift and witness
multiplicity are explicit in the initial integer x.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.LabelHeight RationalSections.Compactness
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Row

variable {k J : Type*} [Field k] {w : k} {x d : ℕ}

def need (x : ℕ) := P (cap x)
def rate (x : ℕ) := ((2*seed x : ℕ) : ℝ)⁻¹
def reach (x : ℕ) := 2*seed x * stepDepth (cap x+1)
def requests (w : k) (x : ℕ) (h : RatFunc k) :=
  (scalars w (cap x)).image (motion h)

def namedEvent (T : Table k) (o v h : RatFunc k) (p : Paint) (W : J → Witness k k) :=
  Seen (color T T.core o v h id p) W

theorem rate_pos (hx : 100 ≤ x) : 0 < rate x := by
  have hs : 0 < seed x := (by omega : 0 < x).trans_le (seed_lower x)
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (by decide) hs))

theorem rate_double (x : ℕ) : rate x + rate x = tolerance x := by
  unfold rate tolerance
  push_cast
  rw [mul_inv]
  ring

theorem reach_bound (hx : 100 ≤ x) : reach x + cap x + 10 ≤ need x := by
  have sc := seed_le_cap x
  have le : 100 ≤ cap x := (hx.trans (seed_lower x)).trans sc
  have m1 := Nat.mul_le_mul_right (cap x) le
  have m2 := Nat.mul_le_mul_right (cap x ^ 2) le
  rw [← sq] at m1
  rw [← pow_succ' (cap x) 2, show (2:ℕ)+1=3 from rfl] at m2
  have c : reach x ≤ 4*cap x^2 + 28*cap x := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 sc)).trans_eq ?_
    unfold stepDepth
    ring
  exact (show reach x + cap x + 10 ≤ cap x ^ 3 by omega).trans
    (Sc.pow_le_P le (by decide))

theorem requested_small {h : RatFunc k} (hh : h ∈ opSet w x)
    {t : k} (ht : RatFunc.C t ∈ opSet w (cap x)) :
    small w (cap x+1) (motion h t) :=
  small_translation (opSet_mul ht (opSet_mono w ((seed_lower x).trans (seed_le_cap x)) hh))

theorem requests_depth {h : RatFunc k} (hh : h ∈ opSet w x)
    {g : Posn k} (hg : g ∈ requests w x h) : small w (cap x+1) g := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hg
  exact requested_small hh (scalar_iff.mp ht)

theorem requests_count (w : k) (x : ℕ) (h : RatFunc k) :
    (requests w x h).card ≤ 2^(2^(2+2*cap x)) := by
  refine Finset.card_image_le.trans (le_trans ?_ (opSet_card w (cap x)))
  refine Finset.card_le_card_of_injOn RatFunc.C ?_ RatFunc.C_injective.injOn
  intro t ht
  exact scalar_iff.mp ht

variable (T : Table k) {f : T.Point → ℝ} {o v h r₀ : RatFunc k}

def cut (w : k) (x : ℕ) (f : T.Point → ℝ) :=
  f * cutoff T w (cap x+1) (2*seed x)

theorem cut_support (w : k) (x : ℕ) (f : T.Point → ℝ)
    (t : T.Point) (ht : t.1 ∉ T.expand w (reach x)) :
    cut T w x f t = 0 := by
  rw [cut,Pi.mul_apply,cutoff_support T _ _ _ t ht,mul_zero]

theorem cut_norm (w : k) (x : ℕ) (hf : FiniteVec T f) (hn : rootNorm T f ≤ 1) :
    rootNorm T (cut T w x f) ≤ 1 :=
  (cutoff_norm T w _ _ hf).trans hn

theorem cut_drift (hh : h ∈ opSet w x) (hf : FiniteVec T f) (hn : rootNorm T f ≤ 1)
    (dg : ∀ g ∈ requests w x h, rootNorm T (shift T g f - f) ≤ rate x) :
    Drift T h (cut T w x f) w (cap x) (tolerance x) := by
  intro t ht
  exact (cutoff_shift T (requested_small hh ht) (2*seed x) hf hn).trans
    ((add_le_add (dg _ (Finset.mem_image.mpr ⟨t,scalar_iff.mpr ht,rfl⟩)) le_rfl).trans_eq
      (rate_double x))

theorem cut_energy (hx : 100 ≤ x) (w : k)
    (f : T.Point → ℝ) (p : Paint) (W : J → Witness k k)
    (E₀ : T.Active → Prop) (sub : ∀ i, E₀ i → namedEvent T o v h p W i) :
    T.energyOn E₀ f ≤ mass (density T (T.expand w (reach x)) (cut T w x f))
      (Seen (color T (T.expand w (reach x)) o v h id p) W) := by
  let U := T.expand w (reach x)
  let I : T.Active ↪ T.Rows U := {
    toFun := fun i => (⟨i.1.val,core_subset_expand T w (reach x) i.1.property⟩,i.2)
    inj' := by
      intro i j e
      obtain ⟨h1,h2⟩ := Prod.mk.inj e
      exact Prod.ext (Subtype.ext (congrArg (fun t : ↥U => t.val) h1)) h2 }
  let g := fun t : T.Rows U => density T U (cut T w x f) t * flag (Seen (color T U o v h id p) W t)
  have pos : 0 < 2*seed x := Nat.mul_pos (by decide)
    ((by omega : 0 < x).trans_le (seed_lower x))
  calc
    T.energyOn E₀ f ≤ ∑ i : T.Active, g (I i) := by
      apply Finset.sum_le_sum
      intro i _
      change T.wt i * flag (E₀ i) * f (row T T.core i)^2 ≤
        T.wt i * (f (row T T.core i) * cutoff T w (cap x+1) (2*seed x) (row T T.core i))^2 *
          flag (namedEvent T o v h p W i)
      rw [cutoff_core T _ _ pos (show (row T T.core i).1 ∈ T.core from i.1.property),mul_one,
        mul_right_comm]
      exact mul_le_mul_of_nonneg_left (flag_mono (sub i))
        (mul_nonneg (T.wt_nn _) (sq_nonneg _))
    _ = ∑ t ∈ Finset.univ.image I, g t := (Finset.sum_image I.injective.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => mul_nonneg (density_nn T U _ _) (flag_nn _))

variable [CharZero k] [Fintype J] {α : ℝ} {W : J → Witness k k}

/-- Note H for every finite-support function on the entire table, all
tested translations along h, and any subevent of the named witnesses. -/
theorem translation_exclusion (ha : α ∈ Set.Ioc (0:ℝ) 1)
    (hx : 100 ≤ x) (inv : α⁻¹ ≤ (x:ℝ))
    (marks : Marks w x o v h r₀ W)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hd : need x ≤ d) (p : Paint)
    (E₀ : T.Active → Prop) (sub : ∀ i, E₀ i → namedEvent T o v h p W i) :
    TranslationExclusion T E₀ (requests w x h) α (rate x) := by
  intro f hf pos upper hn dg
  have hcut (t : T.Point) : cut T w x f t ^ 2 ≤ 1 := by
    have ok := cutoff_unit T w (cap x+1) (2*seed x) t
    exact pow_le_one₀ (mul_nonneg (pos t) ok.1) (mul_le_one₀ (upper t) ok.1 ok.2)
  have small := exclusion ha hx inv marks test size (Finset.Subset.refl _)
    ((reach_bound hx).trans hd) p _ hcut (cut_support T w x f) (cut_norm T w x hf hn)
    (cut_drift T marks.h_small hf hn dg)
  exact (cut_energy T hx w f p W E₀ sub).trans_lt small

#print axioms reach_bound
#print axioms cut_energy
#print axioms translation_exclusion
end ConcreteF.Row
