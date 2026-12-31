import PencilAlgebra
import ChartOps

/-!
# The two affine-function differences obtained from a nonconcurrent triple

A graph is stored as (intercept, slope), as in ChartCert. The determinant
is exactly the one used by the nonconcurrency lemma. Both coefficients
of the inverse change of basis use at most four extra operations along
each path in the expression, also for a change of center.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions
open ConcreteF.SecondChart (Bdd det)
noncomputable section
namespace ConcreteF.TriEnergy.Pencil

variable {k : Type*} [Field k] {u v w z : k × k}

def delta (u v : k × k) (s : k) : Posn k :=
  rowShift (u.2-v.2) (u.1-v.1) s

def leftCoeff (u v w z : k × k) :=
  ((u.2-w.2)*z.1 - (u.1-w.1)*z.2) / det u v w

def rightCoeff (u v w z : k × k) :=
  ((u.1-v.1)*z.2 - (u.2-v.2)*z.1) / det u v w

theorem delta_comm (u v w : k × k) (s t : k) :
    Commute (delta u v s) (delta u w t) :=
  rowShift_commute _ _ _ _ _ _

theorem solve_shift (ne : det u v w ≠ 0) (z : k × k) (s : k) :
    rowShift z.2 z.1 s = delta u v (s*leftCoeff u v w z) *
      delta u w (s*rightCoeff u v w z) := by
  unfold delta rowShift
  rw [rowMap_mul]
  simp only [Units.val_one,one_mul]
  congr 1 <;> unfold leftCoeff rightCoeff <;> field_simp <;> unfold det <;> ring

theorem solve_dilation (ne : det u v w ≠ 0) (z : k × k) (r : kˣ) :
    rowOp z.2 z.1 r =
      delta u v ((1-r.val)*leftCoeff u v w (z-u)) *
      delta u w ((1-r.val)*rightCoeff u v w (z-u)) * rowOp u.2 u.1 r := by
  rw [rowOp_change u.2 u.1 z.2 z.1]
  exact congrArg (· * rowOp u.2 u.1 r) (solve_shift ne (z-u) (1-r.val))

variable {ω : k} {d : ℕ}

theorem sub_mem (hu : Bdd ω d u) (hv : Bdd ω d v) :
    Bdd ω (d+1) (u-v) := by
  unfold Bdd
  rw [Prod.fst_sub,Prod.snd_sub,map_sub,map_sub]
  exact ⟨opSet_sub hu.1 hv.1,opSet_sub hu.2 hv.2⟩

theorem det_mem (hu : Bdd ω d u) (hv : Bdd ω d v) (hw : Bdd ω d w) :
    RatFunc.C (det u v w) ∈ opSet ω (d+3) := by
  simp only [det,map_sub,map_mul]
  exact opSet_sub (opSet_mul (opSet_sub hu.2 hv.2) (opSet_sub hw.1 hv.1))
    (opSet_mul (opSet_sub hu.1 hv.1) (opSet_sub hw.2 hv.2))

theorem leftCoeff_mem (hu : Bdd ω d u) (hv : Bdd ω d v) (hw : Bdd ω d w)
    (hz : Bdd ω (d+1) z) : RatFunc.C (leftCoeff u v w z) ∈ opSet ω (d+4) := by
  rw [leftCoeff,map_div₀]
  refine opSet_div ?_ (det_mem hu hv hw)
  simp only [map_sub,map_mul]
  exact opSet_sub (opSet_mul (opSet_sub hu.2 hw.2) hz.1)
    (opSet_mul (opSet_sub hu.1 hw.1) hz.2)

theorem rightCoeff_mem (hu : Bdd ω d u) (hv : Bdd ω d v) (hw : Bdd ω d w)
    (hz : Bdd ω (d+1) z) : RatFunc.C (rightCoeff u v w z) ∈ opSet ω (d+4) := by
  rw [rightCoeff,map_div₀]
  refine opSet_div ?_ (det_mem hu hv hw)
  simp only [map_sub,map_mul]
  exact opSet_sub (opSet_mul (opSet_sub hu.1 hv.1) hz.2)
    (opSet_mul (opSet_sub hu.2 hv.2) hz.1)

theorem delta_small {s : k} (hu : Bdd ω d u) (hv : Bdd ω d v)
    (hs : RatFunc.C s ∈ opSet ω (d+1)) : small ω (d+3) (delta u v s) := by
  have diff := sub_mem hu hv
  exact rowShift_small diff.2 diff.1 hs

#print axioms solve_shift
#print axioms solve_dilation
#print axioms leftCoeff_mem
#print axioms rightCoeff_mem
#print axioms delta_small
end ConcreteF.TriEnergy.Pencil
