import ExactTestsData

/-!
A computable linear order on the finite label type. The integer values
of each row are read in increasing order of the column number.
-/

namespace ConcreteF

def matrixRows {D m : ℕ} (a : Mat D m) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn fun j => (a i j).val

theorem matrixRows_inj {D m : ℕ} : Function.Injective (@matrixRows D m) := by
  intro a b h
  have u := List.ofFn_injective h
  exact funext fun i => funext fun j =>
    Subtype.ext (congrFun (List.ofFn_injective (congrFun u i)) j)

section
attribute [-instance] Int.instConditionallyCompleteLinearOrder

@[instance_reducible] def dataMatOrder (D m : ℕ) : LinearOrder (Mat D m) :=
  LinearOrder.lift' matrixRows matrixRows_inj

section
variable {D m : ℕ}
private def dataLe (x y : Mat D m) := matrixRows x ≤ matrixRows y

local instance dataLeDec : DecidableRel (@dataLe D m) := fun x y =>
  inferInstanceAs (Decidable (matrixRows x ≤ matrixRows y))

local instance dataLeTr : IsTrans (Mat D m) dataLe :=
  ⟨fun x y z hxy hyz => le_trans (a := matrixRows x) (b := matrixRows y) (c := matrixRows z) hxy hyz⟩

local instance dataLeAs : Std.Antisymm (@dataLe D m) :=
  ⟨fun _ _ hxy hyx => matrixRows_inj (le_antisymm hxy hyx)⟩

local instance dataLeTo : Std.Total (@dataLe D m) :=
  ⟨fun x y => le_total (matrixRows x) (matrixRows y)⟩

def sortedMarks (s : Finset (Mat D m)) : List (Mat D m) :=
  s.sort dataLe

theorem sortedMarks_mem {s : Finset (Mat D m)} {a : Mat D m} :
    a ∈ sortedMarks s ↔ a ∈ s :=
  Finset.mem_sort dataLe

theorem sortedMarks_nodup (s : Finset (Mat D m)) : (sortedMarks s).Nodup :=
  Finset.sort_nodup s dataLe

end

end

#print axioms matrixRows_inj
#print axioms dataMatOrder
#print axioms sortedMarks_mem
end ConcreteF
