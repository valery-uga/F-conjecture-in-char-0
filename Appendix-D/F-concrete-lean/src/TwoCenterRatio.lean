import TwoCenterDefs
import StarsProfileDepth

/-!
# One finite list of translation parameters and dilation ratios

For any scalar-depth cutoff d, select a common offset avoiding the
exceptional denominator on the entire list. A translation by one cannot
preserve a nonempty finite subset of a characteristic-zero field. This
gives an offset of depth d+3, regardless of the length of the list.
-/

open scoped Classical
noncomputable section
namespace ConcreteF.TwoCenter

variable {k : Type*} [Field k] {w : k} {d : ℕ}

theorem conj_motion (x h : RatFunc k) (r : kˣ) (s : k) :
    dilation x r * Row.motion h s * (dilation x r)⁻¹ =
      Row.motion h ((r:k)*s) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext1 z
  simp only [Equiv.Perm.mul_apply,dilation_apply,Row.motion,Motions.translation_apply,map_mul]
  ring

theorem change_center (x h : RatFunc k) (r : kˣ) (c s : k)
    (hr : (r:k) = (c+s+1)⁻¹) :
    (dilation x r)⁻¹ * dilation (x+h) r = Row.motion h c * Row.motion h s := by
  have hr1 : (r:k)*(c+s+1) = 1 := by
    have nz : c+s+1 ≠ 0 := fun hz => r.ne_zero (by rw [hr,hz,inv_zero])
    rw [hr,inv_mul_cancel₀ nz]
  have H : RatFunc.C (r:k)*(RatFunc.C c+RatFunc.C s+1) = 1 := by
    rw [← map_add,← map_one RatFunc.C,← map_add,← map_mul,hr1]
  rw [inv_mul_eq_iff_eq_mul]
  ext1 z
  simp only [Equiv.Perm.mul_apply,dilation_apply,Row.motion,Motions.translation_apply]
  linear_combination -h * H

def shifts (w : k) (d : ℕ) (h : RatFunc k) :=
  (Row.scalars w d).image (Row.motion h)

theorem shifts_one (w : k) (d : ℕ) (h : RatFunc k) : 1 ∈ shifts w d h := by
  refine Finset.mem_image.mpr ⟨0,Row.scalar_zero _ _,?_⟩
  ext1 z
  simp [Row.motion]

theorem shifts_mem {h : RatFunc k} {m : Posn k} :
    m ∈ shifts w d h ↔ ∃ s : k, RatFunc.C s ∈ opSet w d ∧ Row.motion h s = m := by
  simp only [shifts,Finset.mem_image,Row.scalar_iff]

theorem shifts_mono {h : RatFunc k} {a : ℕ} (ha : d ≤ a) :
    shifts w d h ⊆ shifts w a h :=
  Finset.image_mono (Row.motion h) (Row.scalar_mono w ha)

theorem shifts_add {h : RatFunc k} {m n : Posn k}
    (hm : m ∈ shifts w d h) (hn : n ∈ shifts w d h) :
    m*n ∈ shifts w (d+7) h := by
  obtain ⟨s,hs,rfl⟩ := shifts_mem.mp hm
  obtain ⟨t,ht,rfl⟩ := shifts_mem.mp hn
  exact shifts_mem.mpr ⟨s+t, by rw [map_add]; exact opSet_mono _ (by omega) (opSet_add hs ht),
    Row.motion_add _ _ _⟩

theorem shifts_conj {h x : RatFunc k} {r : kˣ} {m : Posn k}
    (hr : RatFunc.C (r:k) ∈ opSet w (d+6)) (hm : m ∈ shifts w d h) :
    dilation x r * m * (dilation x r)⁻¹ ∈ shifts w (d+7) h := by
  obtain ⟨s,hs,rfl⟩ := shifts_mem.mp hm
  exact shifts_mem.mpr ⟨(r:k)*s, by rw [map_mul]; exact opSet_mul hr (opSet_mono _ (by omega) hs),
    (conj_motion _ _ _ _).symm⟩

variable [CharZero k]

theorem scalar_edge (w : k) (d : ℕ) :
    ∃ a : k, a ∈ Row.scalars w d ∧ a+1 ∉ Row.scalars w d := by
  by_contra! fail
  let L := Row.scalars w d
  have all (n : ℕ) : (n:k) ∈ L := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact Row.scalar_zero _ _
    | succ n ih => rw [Nat.cast_succ]; exact fail _ ih
  have le := Finset.card_le_card_of_injOn (s := Finset.range (L.card+1)) (t := L)
    (fun n : ℕ => (n:k)) (fun n _ => all n) Nat.cast_injective.injOn
  rw [Finset.card_range] at le
  omega

theorem ratios (w : k) (d : ℕ) (x h : RatFunc k) :
    ∃ (c : k) (r : ↥(shifts w d h) → kˣ),
      (∀ i, RatFunc.C (r i : k) ∈ opSet w (d+6)) ∧
      ∀ i, (dilation x (r i))⁻¹ * dilation (x+h) (r i) = Row.motion h c * i.val := by
  obtain ⟨a,ha,hn⟩ := scalar_edge w d
  let c := 0-((a+1)+1)
  have hc : RatFunc.C c ∈ opSet w (d+3) := by
    simp only [c,map_sub,map_add,map_zero,map_one]
    exact opSet_sub (opSet_zero _ _) (opSet_add
      (opSet_add (Row.scalar_iff.mp ha) (opSet_one _ _)) (opSet_one _ _))
  choose s small eq using fun i : ↥(shifts w d h) => shifts_mem.mp i.property
  have nz (i) : c+s i+1 ≠ 0 := by
    intro e
    have h : s i = a+1 := by dsimp only [c] at e; linear_combination e
    exact hn (h ▸ Row.scalar_iff.mpr (small i))
  let r (i) := Units.mk0 ((c+s i+1)⁻¹) (inv_ne_zero (nz i))
  refine ⟨c,r,fun i => ?_,fun i => ?_⟩
  · simp only [r,Units.val_mk0,map_inv₀,map_add,map_one]
    exact opSet_inv (opSet_add (opSet_add hc (opSet_mono _ (by omega) (small i))) (opSet_one _ _))
  · exact (change_center x h (r i) c (s i) rfl).trans (by rw [eq i])

#print axioms ratios
end ConcreteF.TwoCenter
