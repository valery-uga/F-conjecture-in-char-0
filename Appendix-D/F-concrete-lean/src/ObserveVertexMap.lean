import ObserveEndpoints

/-! Translate the three normalized experiments back to the original chart. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.Windows.Observe.Horizontal
set_option maxHeartbeats 850000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open RationalSections.Compactness (Paint)

structure Face where
  x : Pt Ground
  y : Pt Ground
  z : Pt Ground
  good : Good x y z

namespace Face
variable (d : Face)

def side := sec d.z - sec d.y
def vertex : Fin 3 → RatFunc Ground := ![fourth d.x d.y d.z,sec d.y,sec d.z]
def coord : Fin 3 → Posn Ground := ![gT d.good,west d.good,east d.good]
def star : Fin 3 → Bool := ![false,true,true]
def change (u : Ground) : Fin 3 → RatFunc Ground := ![C u,C (-u)*X,C u*X]
def rename : Fin 3 → Paint :=
  ![⟨1,rfl⟩,⟨Equiv.swap 2 3 * Equiv.swap 1 2,by decide⟩,⟨Equiv.swap 1 3,by decide⟩]

def named (χ : RatFunc Ground → Fin 4) :=
  χ (sec d.x) = 1 ∧ χ (sec d.y) = 2 ∧ χ (sec d.z) = 3 ∧ χ (fourth d.x d.y d.z) = 1

theorem moved (u : Ground) (k : Fin 3) :
    d.coord k (X+change u k) = d.vertex k + C u*d.side := by
  fin_cases k
  · exact (push_constant d.good u X).trans (by rw [gT_X]; rfl)
  · exact west_shift d.good u
  exact east_shift d.good u

theorem active {χ : RatFunc Ground → Fin 4} (h : d.named χ) (k : Fin 3) :
    (rename k).val (χ (d.coord k X)) = 1 ∧
    (rename k).val (χ (d.coord k 0)) = 2 ∧
    (rename k).val (χ (d.coord k (endpoint (star k)))) = 3 := by
  fin_cases k <;>
    simp [coord,rename,star,endpoint,west_x,west_zero,west_square,east_x,east_zero,east_square,
      h.2.1,h.2.2.1,h.2.2.2] <;> decide

theorem changed (u : Ground) (k : Fin 3) (χ : RatFunc Ground → Fin 4)
    (h : (rename k).val (χ (d.coord k (X+change u k))) = 1) :
    χ (d.vertex k + C u*d.side) = k.succ := by
  rw [d.moved] at h
  exact (rename k).val.injective (h.trans (by fin_cases k <;> decide))

#print axioms active
end Face
end ConcreteF.Windows.Observe.Horizontal
