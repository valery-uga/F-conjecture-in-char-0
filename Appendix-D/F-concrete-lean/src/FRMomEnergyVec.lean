import TableExpanded
import FRMomEnergyLaw

/-!
# Norms and the exact group action on table points

The group coordinate ranges over the full set of permutations. All
summations used for weighted norm identities have finite support.
-/

open scoped Classical BigOperators
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k] (T : Table k)

/-- Weighted squared norm on all group positions, using table weight. -/
def sqNorm (f : T.Point → ℝ) := ∑' i : T.Point, T.vol i * f i ^ 2

def shift (g : Posn k) (f : T.Point → ℝ) (i : T.Point) := f (T.act g⁻¹ i)

def indicator (W : T.Active → Prop) (i : T.Point) :=
  flag (∃ h : i.1 ∈ T.core, W (⟨i.1,h⟩,i.2))

def row (U : Finset (Posn k)) (j : T.Rows U) : T.Point := (j.1.val, j.2)

theorem row_injective (U : Finset (Posn k)) : Function.Injective (row T U) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  obtain ⟨h1,h2⟩ := Prod.mk.inj e
  exact Prod.ext (Subtype.ext h1) h2

theorem sqNorm_nn (f : T.Point → ℝ) : 0 ≤ sqNorm T f :=
  tsum_nonneg fun _ => mul_nonneg (div_nonneg (T.nn _) (Nat.cast_nonneg _)) (sq_nonneg _)

theorem sqNorm_rows (U : Finset (Posn k)) (f : T.Point → ℝ)
    (h : ∀ i, i.1 ∉ U → f i = 0) :
    sqNorm T f = wgt (T.W U) (fun j => f (j.1.val,j.2)^2) := by
  let s := Finset.univ.image (row T U)
  have support (i : T.Point) (hi : i ∉ s) : T.vol i * f i ^ 2 = 0 := by
    have hu : i.1 ∉ U := fun hh => hi (Finset.mem_image.mpr
      ⟨(⟨i.1,hh⟩,i.2), Finset.mem_univ _, rfl⟩)
    rw [h i hu]; simp
  rw [sqNorm, tsum_eq_sum support, Finset.sum_image (row_injective T U).injOn]
  rfl

theorem sqNorm_shift (g : Posn k) (f : T.Point → ℝ) :
    sqNorm T (shift T g f) = sqNorm T f := by
  simpa only [sqNorm, shift, Table.vol_act] using
    (T.act g⁻¹).tsum_eq (fun i => T.vol i * f i ^ 2)

theorem shift_one (f : T.Point → ℝ) : shift T 1 f = f := by
  funext i
  rw [shift, inv_one, Table.act_one]
  rfl

theorem shift_mul (g h : Posn k) (f : T.Point → ℝ) :
    shift T (g*h) f = shift T g (shift T h f) := by
  funext i
  rw [shift, mul_inv_rev, Table.act_mul]
  rfl

theorem shift_zero (g : Posn k) : shift T g 0 = 0 := rfl

theorem indicator_support (W : T.Active → Prop) (i : T.Point)
    (hi : i.1 ∉ T.core) : indicator T W i = 0 :=
  flag_false (fun ⟨h,_⟩ => hi h)

theorem indicator_at (W : T.Active → Prop) (i : T.Active) :
    indicator T W (row T T.core i) = flag (W i) := by
  have e : (∃ h : i.1.val ∈ T.core, W (⟨i.1.val,h⟩,i.2)) ↔ W i :=
    ⟨fun ⟨_,hi⟩ => hi, fun hi => ⟨i.1.property,hi⟩⟩
  exact congrArg flag (propext e)

theorem sqNorm_indicator (W : T.Active → Prop) :
    sqNorm T (indicator T W) = mass T.wt W := by
  rw [sqNorm_rows T T.core _ (indicator_support T W)]
  apply Finset.sum_congr rfl
  intro j _
  change T.wt j * indicator T W (row T T.core j)^2 = T.wt j * flag (W j)
  rw [indicator_at]
  by_cases hj : W j <;> simp [hj]

theorem shift_support {w : k} {d : ℕ} {g : Posn k}
    (hg : small w d g) (f : T.Point → ℝ) (hf : ∀ i, i.1 ∉ T.core → f i = 0)
    (i : T.Point) (hi : i.1 ∉ T.expand w d) :
    shift T g f i = 0 := by
  apply hf
  intro h
  apply hi
  exact Finset.mem_image₂.mpr ⟨g, mem_pool.mpr hg, g⁻¹*i.1,h,mul_inv_cancel_left _ _⟩

variable {A : Type*} [Fintype A]

def mix (q : A → ℝ) (f : A → T.Point → ℝ) : T.Point → ℝ :=
  fun i => wgt q (fun a => f a i)

theorem shift_mix (g : Posn k) (q : A → ℝ) (f : A → T.Point → ℝ) :
    shift T g (mix T q f) = mix T q (fun a => shift T g (f a)) := rfl

theorem mix_support (q : A → ℝ) (f : A → T.Point → ℝ) (U : Finset (Posn k))
    (hf : ∀ a i, i.1 ∉ U → f a i = 0) (i : T.Point) (hi : i.1 ∉ U) :
    mix T q f i = 0 :=
  Finset.sum_eq_zero fun a _ => mul_eq_zero.mpr (.inr (hf a i hi))

#print axioms sqNorm_shift
#print axioms sqNorm_rows
#print axioms sqNorm_indicator
#print axioms shift_mul
end ConcreteF.TriEnergy
