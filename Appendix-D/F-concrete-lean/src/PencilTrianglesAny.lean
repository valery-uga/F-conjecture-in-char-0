import PencilTriangles
import MoveVertexCover
import ChartCert

/-!
# All triples and their incident coefficient graphs

Including collinear or repeated triples in a list costs no extra loss.
Their tricoloring events have exactly zero mass by the finite height
identities. The coordinates of every edge match the representation used
by SecondChart.nonconcurrent.
-/
open scoped Classical NumberField
open RationalSections ExplicitCurve
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.SecondChart (Bdd OnGraph sec det)
noncomputable section
namespace ConcreteF.Pencil
set_option maxRecDepth 4900
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

section Geometry
variable {k : Type*} [Field k] {x y z : Pt k} {u : ℕ} {w : k}

def line (i : Side x y z) : Pt k := (threeC x y z i.val,threeM x y z i.val)

theorem line_bdd (hx : Bdd w u x) (hy : Bdd w u y) (hz : Bdd w u z)
    (i : Side x y z) : Bdd w (u+4) (line i) :=
  ⟨(Tree.threeLine_mem hx hy hz i.val).2.1,(Tree.threeLine_mem hx hy hz i.val).1⟩

theorem graph_both (h : x.1 ≠ y.1) :
    OnGraph (sideC x y,sideM x y) x ∧ OnGraph (sideC x y,sideM x y) y := by
  simp only [OnGraph,add_comm (sideC x y),side_left,side_right x y h.symm,and_self]

theorem incident (i : Side x y z) : SecondChart.Side (line i) x y z := by
  obtain ⟨i,h⟩ := i
  fin_cases i
  · exact .inr (.inr (graph_both (x := y) (y := z) h))
  · exact .inr (.inl (graph_both (x := z) (y := x) h).symm)
  exact .inl (graph_both (x := x) (y := y) h)

open RationalSections.LabelHeight in
theorem zero_height (hd : det x y z = 0) : H {sec x,sec y,sec z} = 0 := by
  by_cases xy : x.1 = y.1
  · by_cases xz : x.1 = z.1
    · simpa only [sec,lin,← xy,← xz,mul_one] using
        on_line (RatFunc.C x.1*RatFunc.X) 1 x.2 y.2 z.2
    rw [show ({sec x,sec y,sec z} : Finset (RatFunc k)) = {sec x,sec z,sec y} by
      ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto]
    apply MoveVertex.height_on
    apply MoveVertex.on_of_det xz
    unfold det at *
    linear_combination -hd
  exact MoveVertex.height_on (MoveVertex.on_of_det xy hd)
end Geometry

variable {T : Table Ground} {A d u : ℕ} {α η : ℝ} {x y z : Pt Ground}

theorem zero_event (test : T.tests omegaK d) (lim : u+2 ≤ d)
    (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (hd : det x y z = 0) : mass T.wt (rowEvent T x y z) = 0 := by
  have h := T.law test {sec x,sec y,sec z}
    (Finset.insert_subset (opSet_mono _ lim hx.sec_mem)
      (Finset.insert_subset (opSet_mono _ lim hy.sec_mem)
        (Finset.singleton_subset_iff.mpr (opSet_mono _ lim hz.sec_mem))))
  refine Eq.trans ?_ (h.trans (zero_height hd))
  apply Finset.sum_congr rfl
  intro i _
  simp only [rowEvent,flag_tri,flag_seen,Finset.image_insert,Finset.image_singleton]

theorem any_sides (K : Size)
    (big : primeP ≤ A) (degree : primeP ≤ u+4)
    (base : scalarBound (u+4) ≤ A) (flat : scalarBound primeP ≤ A) (input : u ≤ A)
    (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (ha : 0 < α) (ha1 : α ≤ 1) (he : 0 < η)
    (tol : (driftRate α η)⁻¹ ≤ A)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 1 K A + 3*u + 30 ≤ d) :
    SideCover T K A (H 1 K A + 3*u + 22) x y z α (η/4) := by
  by_cases hd : det x y z = 0
  · have zero := zero_event test (by omega) hx hy hz hd
    obtain ⟨a,b,ha',hb,be,_⟩ :=
      horizontal_sides K big flat ha ha1 he tol test expanded (by omega)
    refine ⟨a,b,ha',hb,by omega,fun _ => 0,?_,fun _ => ?_⟩
    · exact lt_of_le_of_lt (mass_mono T.wt_nn (fun _ h => h.1)) (zero.trans_lt ha)
    refine ⟨finiteVec_zero T, le_rfl, fun _ => zero_le_one,
      (rootNorm_zero T).trans_le zero_le_one, fun _ _ => rfl,fun _ _ => ?_⟩
    rw [shift_zero,sub_zero,rootNorm_zero]
    positivity
  exact triangle_sides K big degree base flat input hd hx hy hz ha ha1 he tol test expanded lim

#print axioms incident
#print axioms line_bdd
#print axioms any_sides
end ConcreteF.Pencil
