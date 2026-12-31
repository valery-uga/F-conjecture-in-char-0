import FlatLast

/-!
# Five labels certifying the exceptional row test

On the prescribed side take the two endpoints and the inactive Hesse
partner. Off the line take the first vertex and an inactive partner.
Use the constant direction 1 as a transversal to the supporting side.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.SecondChart
open ConcreteF.TriEnergy
open RatFunc (C)
noncomputable section
namespace ConcreteF.Oblique
set_option maxHeartbeats 1000000
set_option maxRecDepth 4400

variable {k : Type*} [Field k] {x y z l a : Pt k}

theorem position (ne : z.1 ≠ y.1) (x : Pt k) :
    Row.basePoint (sec y) 1 (sec z-sec y) (offset x y z) (ratio x y z) = sec x := by
  have e := congrArg (C : k → RatFunc k)
    (show ratio x y z*ell y z = x.1-y.1 from div_mul_cancel₀ _ (sub_ne_zero.mpr ne))
  simp only [ell,map_mul,map_sub] at e
  simp only [Row.basePoint,offset,sec,lin,map_sub,map_mul,mul_one]
  linear_combination RatFunc.X * e

theorem on_axis (ne : z.1 ≠ y.1) (e : runs (sec y) (sec z-sec y) (sec a)) :
    Row.basePoint (sec y) 1 (sec z-sec y) 0 (ratio a y z) = sec a := by
  rw [Row.basePoint,map_zero,zero_mul,add_zero]
  exact (ManyPole.line_ratio ne e).symm

theorem transverse (ne : z.1 ≠ y.1) (e : ¬runs (sec y) (sec z-sec y) (sec l)) :
    offset l y z ≠ 0 := by
  intro q
  have eq := position ne l
  rw [q,Row.basePoint,map_zero,zero_mul,add_zero] at eq
  exact e ⟨_,eq.symm⟩

def five (x y z a l : Pt k) : Fin 5 → Row.Witness k k :=
  ![⟨⟨0,0⟩,1⟩,⟨⟨0,1⟩,2⟩,⟨⟨0,ratio a y z⟩,0⟩,
    ⟨⟨offset x y z,ratio x y z⟩,3⟩,⟨⟨offset l y z,ratio l y z⟩,0⟩]

theorem verified (h : Good x y z) (off : ¬runs (sec y) (sec z-sec y) (sec l)) (a : Pt k) :
    Row.Witnessed (five x y z a l) := by
  refine ⟨⟨1,3,h.off.symm,?_⟩,⟨0,3,h.off.symm,?_⟩,.inr ⟨4,rfl,?_,transverse h.zy off,rfl⟩⟩
  · exact (by unfold Row.names; decide : Row.names 1 2 3)
  · exact (by unfold Row.names; decide : Row.names 2 1 3)
  intro c hc
  fin_cases c
  · exact ⟨2,rfl,rfl⟩
  · exact ⟨0,rfl,rfl⟩
  · exact ⟨1,rfl,rfl⟩
  exact (hc rfl).elim

variable {n d : ℕ} {w : k}

theorem marks (h : Good x y z) (off : ¬runs (sec y) (sec z-sec y) (sec l))
    (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z)
    (ha : Bdd w n a) (hl : Bdd w n l) (le : n+4 ≤ d) :
    Row.Marks w d (sec y) 1 (sec z-sec y) 1 (five x y z a l) := by
  have le2 : n+2 ≤ d := by omega
  have z0 : C (0:k) ∈ opSet w d := by rw [map_zero]; exact opSet_zero _ _
  have z1 : C (1:k) ∈ opSet w d := by rw [map_one]; exact opSet_one _ _
  have linPt (a : Pt k) : isSection (sec a) := ⟨_,_,rfl⟩
  have var := Quadratic.varying h
  refine ⟨one_ne_zero,⟨1,⟨0,1,by simp [lin]⟩,by simp⟩,
    ⟨_,(linPt z).sub (linPt y),by simp⟩,?_,
    opSet_mono _ le2 hy.sec_mem,opSet_one _ _,opSet_mono _ (by omega : n+3 ≤ d) (side_mem hy hz),
    ?_,?_,by decide,verified h off a⟩
  · intro c e
    have eq : C c ≠ 0 := left_ne_zero_of_mul (e.symm.trans_ne one_ne_zero)
    exact var ⟨c⁻¹,by rw [map_inv₀,←one_div,e, mul_div_cancel_left₀ _ eq]⟩
  · intro j
    fin_cases j
    · exact z0
    · exact z0
    · exact z0
    · exact opSet_mono _ le (offset_mem hx hy hz)
    exact opSet_mono _ le (offset_mem hl hy hz)
  intro j
  fin_cases j
  · exact z0
  · exact z1
  · exact opSet_mono _ le2 (ratio_mem ha hy hz)
  · exact opSet_mono _ le2 (ratio_mem hx hy hz)
  exact opSet_mono _ le2 (ratio_mem hl hy hz)

#print axioms verified
#print axioms marks
end ConcreteF.Oblique
