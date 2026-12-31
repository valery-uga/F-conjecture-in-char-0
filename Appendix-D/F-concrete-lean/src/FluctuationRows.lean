import FluctuationDigit

/-!
# Exact shifts used for the exceptional row of Note H

The unshifted first and second entries are on row zero. The last entry
is on row r i. The product samples are the fixed finite digit arrays
of FluctuationDigit.
-/
open scoped BigOperators Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.FourShifts
open Finset Function
noncomputable section
namespace ConcreteF.Fluct

variable {I K : Type*} [Field K] [Fintype I] {N : ℕ}

abbrev Box3 (D : Finset K) := ↥D × ↥D × ↥D
abbrev RowSample (I : Type*) (D : Finset K) (N : ℕ) := I → Digit I (Box3 D) N

def boxShift (D : Finset K) (u : Box3 D) : Triple K := (u.1.val,u.2.1.val,u.2.2.val)

def rowDelta (r : I → K) (D : Finset K) (s : RowSample I D N) : Quad K :=
  offset r (fun i => digitSum (requests r (boxShift D) i) (s i))

def rowPerturb (r : I → K) (D : Finset K) (s : RowSample I D N) (i : I) : Triple K :=
  labels (r i) (rowDelta r D s)

def rowQuartet (o h v : RatFunc K) : Quartet K := ⟨o,h,0,0,v⟩

theorem row_m_nonzero (o h v : RatFunc K) (hv : ∀ c : K, v ≠ RatFunc.C c * h)
    (d : Quad K) : ((rowQuartet o h v).perturb d).m ≠ 0 := by
  intro he
  have eq : v + RatFunc.C d.2.2.2 * h = 0 := he
  apply hv (-d.2.2.2)
  rw [map_neg,neg_mul]
  exact eq_neg_of_add_eq_zero_left eq

theorem row_shifted (o h v : RatFunc K) (x : K) (t : Triple K) :
    (rowQuartet o h v).shifted x t =
      (o + RatFunc.C t.1*h, o + RatFunc.C t.2.1*h,
       o + RatFunc.C x*v + RatFunc.C t.2.2*h) := by
  simp [rowQuartet, Quartet.shifted, Quartet.row, first, second, third]

theorem row_entries (o h v : RatFunc K) (r : I → K) (D : Finset K)
    (s : RowSample I D N) (i : I) :
    ((rowQuartet o h v).perturb (rowDelta r D s)).row (r i) =
      (o + RatFunc.C (rowPerturb r D s i).1*h,
       o + RatFunc.C (rowPerturb r D s i).2.1*h,
       o + RatFunc.C (r i)*v + RatFunc.C (rowPerturb r D s i).2.2*h) := by
  rw [Quartet.row_perturb,row_shifted]
  rfl

#print axioms row_m_nonzero
#print axioms row_entries
end ConcreteF.Fluct
