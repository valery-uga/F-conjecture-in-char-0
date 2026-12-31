import FluctuationVariance
import LocalEightRules

/-!
# Four color patterns on the same matrix of constant quartets

All uses of the quartet rule are confined to the given finite support.
The three offsets for each row are linear forms on four parameters.
The row ignores its own direction, and any three other directions give
all triples of offsets.
-/
open scoped BigOperators Classical
open ConcreteF.Final
open RationalSections.FourShifts
open Finset Function
noncomputable section
namespace ConcreteF.Fluct

universe u v w
variable {I : Type v} {K : Type*} [Field K]

/-- At p=0,1,2,3 the required patterns are BCD, ACD, BAD and BCA. -/
def pattern (p : Fin 4) : Triple (Fin 4) :=
  (if p = 1 then 0 else 1, if p = 2 then 0 else 2, if p = 3 then 0 else 3)

def matchesRow (χ : RatFunc K → Fin 4) (p : Fin 4) (row : Triple (RatFunc K)) :=
  χ row.1 = (pattern p).1 ∧ χ row.2.1 = (pattern p).2.1 ∧ χ row.2.2 = (pattern p).2.2

structure Quartet (K : Type*) [Field K] where
  y : RatFunc K
  h : RatFunc K
  u : K
  v : K
  m : RatFunc K

namespace Quartet

variable (z : Quartet K)
def row (r : K) : Triple (RatFunc K) :=
  (first (RatFunc.C r) z.y (RatFunc.C z.u*z.h),
    second (RatFunc.C r) z.y (RatFunc.C z.v*z.h),
    third (RatFunc.C r) z.y (RatFunc.C z.u*z.h) (RatFunc.C z.v*z.h) z.m)

def extra := common z.y (RatFunc.C z.u*z.h) (RatFunc.C z.v*z.h) z.m

def covered (T : Finset (RatFunc K)) (r : I → K) : Prop :=
  z.extra ∈ T ∧ ∀ i, (z.row (r i)).1 ∈ T ∧ (z.row (r i)).2.1 ∈ T ∧ (z.row (r i)).2.2 ∈ T

theorem equation {r : K} (hr : r ≠ 0) (hm : z.m ≠ 0) (hv : RatFunc.C z.v * z.h ≠ 0) :
    (z.extra - (z.row r).1) * ((z.row r).2.2 - (z.row r).2.1) =
    RatFunc.C (r^3*z.u/z.v) * (z.extra - (z.row r).2.1) * ((z.row r).2.2 - (z.row r).1) := by
  have e := ratio (RatFunc.C r) z.y (RatFunc.C z.u*z.h) (RatFunc.C z.v*z.h) z.m hm
    ((map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr hr) hv
  have c : (RatFunc.C r)^3*(RatFunc.C z.u*z.h)/(RatFunc.C z.v*z.h) =
      RatFunc.C (r^3*z.u/z.v) := by
    rw [map_div₀,map_mul,map_pow,← mul_assoc,mul_div_mul_right _ _ (right_ne_zero_of_mul hv)]
  rw [c] at e
  exact e

private theorem forbidden : ∀ p : Fin 4,
    (pattern p).1 ≠ (pattern p).2.1 ∧ (pattern p).1 ≠ (pattern p).2.2 ∧
    (pattern p).2.1 ≠ (pattern p).2.2 ∧
    ¬(p = (pattern p).1 ∨ p = (pattern p).2.1 ∨ p = (pattern p).2.2) := by
  decide +kernel

theorem missing {T : Finset (RatFunc K)} (r : I → K) (hr : ∀ i, r i ≠ 0)
    (hm : z.m ≠ 0) (hc : z.covered T r) (χ : RatFunc K → Fin 4) (hq : QuartetsOn T χ) :
    ∃ p, ∀ i, ¬ matchesRow χ p (z.row (r i)) := by
  by_cases hv : RatFunc.C z.v * z.h = 0
  · by_cases h : χ z.y = 2
    · refine ⟨2, fun i test => ?_⟩
      have a := test.2.1
      simp [row,second,hv,h,pattern] at a
    · refine ⟨0, fun i test => ?_⟩
      exact h (by simpa [row,second,hv,pattern] using test.2.1)
  let p := χ z.extra
  refine ⟨p, fun i test => ?_⟩
  obtain ⟨a,b,c,d⟩ := forbidden p
  obtain ⟨e,f,g⟩ := test
  obtain ⟨hi,hj,hk⟩ := hc.2 i
  have x := hq _ hi _ hj _ hk _ hc.1 _ (z.equation (hr i) hm hv)
    (by rw [e,f]; exact a) (by rw [e,g]; exact b) (by rw [f,g]; exact c)
  rw [e,f,g] at x
  exact d x

/-- The simultaneous perturbation of the four parameters. -/
def perturb (d : Quad K) : Quartet K :=
  ⟨z.y + RatFunc.C d.1 * z.h, z.h, z.u+d.2.1,z.v+d.2.2.1,z.m+RatFunc.C d.2.2.2*z.h⟩

/-- Read a row after independent shifts of its three entries. -/
def shifted (r : K) (e : Triple K) : Triple (RatFunc K) :=
  ((z.row r).1 + RatFunc.C e.1*z.h, (z.row r).2.1 + RatFunc.C e.2.1*z.h,
    (z.row r).2.2 + RatFunc.C e.2.2*z.h)

theorem row_perturb (r : K) (d : Quad K) :
    (z.perturb d).row r = z.shifted r (labels r d) := by
  ext <;> simp only [perturb,shifted,labels,row,first,second,third,map_add,map_mul,map_inv₀,
    map_pow,div_eq_mul_inv] <;> ring

end Quartet

variable [Fintype I] (r : I → K)

/-- The sampled displacement, with one scalar for each kernel direction. -/
def offset (a : I → K) : Quad K := ∑ i, a i • axis (r i)

theorem offset_split (a : I → K) (i : I) (v : K) :
    offset r (update a i v) = v • axis (r i) + ∑ j ∈ univ.erase i, a j • axis (r j) := by
  rw [offset,← add_sum_erase _ _ (mem_univ i),update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

theorem own_ignored {i : I} (hi : r i ≠ 0) (a : I → K) (v : K) :
    labels (r i) (offset r (update a i v)) = labels (r i) (offset r a) := by
  have e (t : K) : labels (r i) (offset r (update a i t)) =
      labels (r i) (∑ j ∈ univ.erase i, a j • axis (r j)) := by
    rw [offset_split,labels_add,own_shift _ hi,zero_add]
  simpa using (e v).trans (e (a i)).symm

omit [Fintype I] in
theorem lifts (hr : ∀ i, r i ≠ 0) (ir : Injective r)
    {i j k l : I} (h : Apart i j k l) (e : Triple K) :
    ∃ u v w : K, labels (r i) (u • axis (r j) + v • axis (r k) + w • axis (r l)) = e :=
  lift_three _ _ _ _ (hr i) (hr j) (hr k) (hr l)
    (ir.ne h.ji) (ir.ne h.ki) (ir.ne h.li) (ir.ne h.jk) (ir.ne h.jl) (ir.ne h.kl)
    e.1 e.2.1 e.2.2

omit [Fintype I] in
theorem directions_span (hr : ∀ i, r i ≠ 0) (ir : Injective r)
    {i j k l : I} (h : Apart i j k l) (d : Quad K) :
    ∃ t u v w : K, d = t • axis (r i) + (u • axis (r j) + v • axis (r k) + w • axis (r l)) :=
  RationalSections.Axes.spans _ _ _ _ (hr i) (hr j) (hr k) (hr l)
    (ir.ne h.ji) (ir.ne h.ki) (ir.ne h.li) (ir.ne h.jk) (ir.ne h.jl) (ir.ne h.kl) d

#print axioms Quartet.missing
#print axioms Quartet.row_perturb
#print axioms lifts
#print axioms directions_span
end ConcreteF.Fluct
