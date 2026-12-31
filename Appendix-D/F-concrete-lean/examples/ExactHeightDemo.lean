import ExactHeight
/-!
Tiny examples of the integer height algorithm. The prime 5 is used
only to exercise the arithmetic on small arrays.
-/
open ConcreteF RationalSections.LabelHeight
namespace Demo
attribute [-instance] Int.instConditionallyCompleteLinearOrder

def mono (j : ℕ) : DataMat 8 2 :=
  fun row col => if row.val = 0 ∧ col.val = j then ⟨1,by decide⟩ else ⟨0,by decide⟩

theorem ne {i j : ℕ} (hi : i ≤ 2) (h : i ≠ j) : mono i ≠ mono j := by
  intro e
  have he := congrArg (fun a : DataMat 8 2 => (a 0 ⟨i,by omega⟩).val) e
  simp [mono,h] at he

def triple (a b c : DataMat 8 2) (u : b ≠ a) (v : c ≠ a) (w : c ≠ b) :
    PsiIndex (DataMat 8 2) :=
  ⟨{c,b,a},by rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
     Finset.card_singleton] <;> simp [u,v,w]⟩

def sample (j : Fin 2) : PsiIndex (DataMat 8 2) :=
  triple (mono 3) (mono j.val) (mono 2)
    (ne (by omega) (by omega)) (ne (by decide) (by decide)) (ne (by decide) (by omega))

#eval exactHeight 5 2 (sample 0)
#eval exactHeight 5 2 (sample 1)
#eval Exact.zeroCo 5 [(1,1),(4,1),(7,1),(10,1),(13,1)]
#eval Exact.zeroCo 5 [(1,1),(4,1),(7,1),(10,1)]
end Demo
