import ExactHeightGCD
import ExactTestsOrder

/-!
# Executable degree calculation on retained integer matrices
-/
open RationalSections.LabelHeight
namespace ConcreteF

namespace Exact
variable {D m : ℕ}

def column (a : Mat D m) (j : Fin (m+1)) : Co :=
  List.ofFn fun i : Fin D => (i.val,(a i j).val)

def rawPoly (a : Mat D m) : Vec := fun j =>
  if h : j < m+1 then column a ⟨j,h⟩ else []

def labels (T : PsiIndex (Mat D m)) : List ↥T.val :=
  (sortedMarks T.val).attach.map (fun t => ⟨t.val,sortedMarks_mem.mp t.property⟩)

theorem labels_full (T : PsiIndex (Mat D m)) (a : ↥T.val) : a ∈ labels T := by
  exact List.mem_map.mpr
    ⟨⟨a.val,sortedMarks_mem.mpr a.property⟩,List.mem_attach _ _,rfl⟩

def pairs (T : PsiIndex (Mat D m)) := (labels T).product (labels T)

theorem pairs_full (T : PsiIndex (Mat D m)) (a : ↥T.val × ↥T.val) :
    a ∈ pairs T :=
  List.mem_product.mpr ⟨labels_full T _,labels_full T _⟩

def rawDiff (T : PsiIndex (Mat D m)) (x : ↥T.val × ↥T.val) : Vec :=
  fun j => subCo (rawPoly x.1.val j) (rawPoly x.2.val j)

def rawDeg (p m : ℕ) (v : Vec) := rawSize p m v - 1

def readHeight {I : Type*} [Fintype I] (p m : ℕ) (L : List I) (A : I → Vec) : ℕ :=
  Finset.univ.sup (fun i => rawDeg p m (A i)) -
    rawDeg p m (gcdAll p m (L.map A))

end Exact

/-- An integer-only implementation of the height of a retained list.
The inputs consist of the prime, the radius and a finite set of matrices.
No field, primitive root, moduli space or geometric data is evaluated. -/
def exactHeight (p m : ℕ) (T : PsiIndex (Mat (2*(p-1)) m)) : ℕ :=
  Exact.readHeight p m (Exact.pairs T) (Exact.rawDiff T)

#print axioms exactHeight
#print axioms Exact.pairs_full

end ConcreteF
