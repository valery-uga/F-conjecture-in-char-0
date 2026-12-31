import FixedAll

/-!
# Locating the prescribed pencil in the confined configurations

The two endpoint copies lie on the same graph. The extra copy of the
first color gives a different point off the graph. All four triangles
then have the same three colors.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Pencil ConcreteF.TriEnergy ConcreteF.Windows
open ConcreteF.SecondChart (Bdd Good OnGraph sec)
noncomputable section
namespace ConcreteF.FixedPencil
set_option maxHeartbeats 1200000
set_option maxRecDepth 4450
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {n : ℕ} {x y z t : Pt Ground} {i : T.Active}
variable {s : Pt Ground × Pt Ground × Pt Ground}

def axis (y z : Pt Ground) := (sideC y z,sideM y z)

theorem axis_small (hy : Bdd omegaK n y) (hz : Bdd omegaK n z) :
    Bdd omegaK (n+4) (axis y z) :=
  ⟨sideC_mem hy hz,opSet_mono _ (by omega : n+2 ≤ n+4) (sideM_mem hy hz)⟩

theorem stays {L : Pt Ground} (a : OnGraph L y) (b : OnGraph L z)
    (e : runs (sec y) (sec z-sec y) (sec t)) : OnGraph L t := by
  obtain ⟨c,h⟩ := e
  have eq : t = (y.1+c*(z.1-y.1),y.2+c*(z.2-y.2)) := by
    apply Two.sec_injective
    rw [h]
    simp only [sec,lin,map_add,map_mul,map_sub]
    ring
  rw [eq]
  unfold OnGraph at *
  dsimp only
  rw [a,b]
  ring

def slots (x y z : ↥(Windows.points n))
    (v : ↥(Windows.points n) × ↥(Windows.points n) × ↥(Windows.points n)) : Code n :=
  fun i => ![![x,v.1,x],![y,v.2.1,y],![z,v.2.2,z]] i.1 i.2

theorem configuration (h : Good x y z) (hx : Bdd omegaK n x)
    (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    (tri : seen {sec x,sec y,sec z} (T.colors i))
    (ex : Support.Extra n x y z (T.colors i) s) :
    existsAt T (axis y z) n i := by
  let X' : ↥(Windows.points n) := ⟨x,(mem_points _).mpr hx⟩
  let Y' : ↥(Windows.points n) := ⟨y,(mem_points _).mpr hy⟩
  let Z' : ↥(Windows.points n) := ⟨z,(mem_points _).mpr hz⟩
  let j := slots X' Y' Z' (⟨s.1,ex.mx⟩,⟨s.2.1,ex.my⟩,⟨s.2.2,ex.mz⟩)
  let r := realize n j
  have a (u) : T.colors i (sec (points r 0 u)) = T.colors i (sec x) := by
    fin_cases u; rfl; exact ex.cx
  have b (u) : T.colors i (sec (points r 1 u)) = T.colors i (sec y) := by
    fin_cases u; rfl; exact ex.cy
  have c (u) : T.colors i (sec (points r 2 u)) = T.colors i (sec z) := by
    fin_cases u; rfl; exact ex.cz
  have graph := graph_both h.zy.symm
  have yes : tricolor (T.colors i (sec x)) (T.colors i (sec y)) (T.colors i (sec z)) ∧
      T.colors i (sec y) ≠ T.colors i (sec z) :=
    (by decide +kernel : ∀ a b c : Fin 4, ({a,b,c} : Finset (Fin 4)) = {1,2,3} →
      tricolor a b c ∧ b ≠ c) _ _ _ (SecondChart.seen_three.mp tri)
  refine ⟨j,⟨?_,?_,?_,fun e => ex.ny (congrArg sec e.symm),
    fun e => ex.nz (congrArg sec e.symm)⟩,fun e => ex.nx (congrArg sec e.symm),?_⟩
  · intro u
    fin_cases u
    · exact graph.1
    exact stays graph.1 graph.2 ex.left
  · intro u
    fin_cases u
    · exact graph.2
    exact stays graph.1 graph.2 ex.right
  · intro u v eq
    exact yes.2 ((b u).symm.trans ((congrArg (fun t => T.colors i (sec t)) eq).trans (c v)))
  intro k
  change tricolor (T.colors i (sec (points r 0 k.1))) (T.colors i (sec (points r 1 k.2)))
    (T.colors i (sec (points r 2 k.2)))
  rw [a,b,c]
  exact yes.1

#print axioms configuration
end ConcreteF.FixedPencil
