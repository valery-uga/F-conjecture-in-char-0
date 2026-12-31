import ExactTestsBox

/-!
Small execution checks only. No evaluation of the proposed input.
The true case below is a synthetic vector test. It has deliberately
inconsistent heights and has no claim to be a geometric example.
-/
open ConcreteF
open RationalSections.LabelHeight

def toyHeight (T : PsiIndex (Fin 4)) : ℕ := if T.val.card = 4 then 1 else 0
def toyCoeffs (T : PsiIndex (Fin 4)) : ℤ := if T.val.card = 4 then -1 else 1

#guard checkBox 5 0 == false
#guard exactSigns (A := Fin 3) 1 (fun _ => 1) == false
#guard testVector toyHeight toyCoeffs == true
#guard testVector toyHeight (fun _ => -1) == false
#eval (sortedMarks (Finset.univ : Finset (DataMat 1 1))).map matrixRows
