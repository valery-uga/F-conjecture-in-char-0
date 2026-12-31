import PencilTrianglesFrame
import PencilTrianglesMotion

/-!
# Side witnesses for an arbitrary noncollinear triple of linear sections

Occurrences are indexed by their opposite vertex, retaining just the
indices of sides with two distinct slopes. All witnesses are on the
original table with its original core.
-/
open scoped Classical NumberField
open RationalSections ExplicitCurve
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField ConcreteF.CRT
open ConcreteF.SecondChart (Bdd Good sec det)
noncomputable section
namespace ConcreteF.Pencil
set_option maxRecDepth 4900
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {k : Type*} [Field k]

abbrev Side (x y z : Pt k) :=
  { i : Fin 3 // ![y.1 ≠ z.1, z.1 ≠ x.1, x.1 ≠ y.1] i }

omit [Field k] in
theorem side_card (x y z : Pt k) : Fintype.card (Side x y z) ≤ 3 :=
  (Fintype.card_le_of_injective (fun i : Side x y z => i.val) Subtype.val_injective).trans
    (by simp)

theorem sideM_rev (x y : Pt k) : sideM x y = sideM y x := by
  unfold sideM
  rw [← neg_sub y.2 x.2,← neg_sub y.1 x.1,neg_div_neg_eq]

theorem sideC_rev (x y : Pt k) (h : x.1 ≠ y.1) : sideC x y = sideC y x := by
  change x.2-sideM x y*x.1 = sideC y x
  rw [sideM_rev]
  linear_combination -(side_right y x h)

variable {T : Table Ground} {K : Size} {A d e u v : ℕ} {α t η : ℝ}
    {x y z : Pt Ground}

abbrev SideCover (T : Table Ground) (K : Size) (A e : ℕ)
    (x y z : Pt Ground) (α t : ℝ) :=
  Covered T K A e (rowEvent T x y z) (fun i : Side x y z => threeM x y z i.val)
    (fun i => threeC x y z i.val) α t

theorem cover_reindex {I J : Type} {m c : I → Ground} {M C : J → Ground}
    {W W' : T.Active → Prop} (r : J → I) (onto : Function.Surjective r)
    (eq : ∀ j, M j = m (r j) ∧ C j = c (r j))
    (sub : ∀ i, W' i → W i) (inc : e ≤ v)
    (cov : Covered T K A e W m c α t) : Covered T K A v W' M C α t := by
  obtain ⟨a,b,ha,hb,lim,f,miss,spec⟩ := cov
  refine ⟨a,b,ha,hb,lim.trans inc,fun j => f (r j),?_,fun j => ?_⟩
  · refine lt_of_le_of_lt (mass_mono T.wt_nn ?_) miss
    rintro i ⟨hi,all⟩
    refine ⟨sub i hi,fun l => ?_⟩
    obtain ⟨j,rfl⟩ := onto l
    exact all j
  obtain ⟨fin,pos,bd,sz,sup,mv⟩ := spec (r j)
  rw [(eq j).1,(eq j).2]
  refine ⟨fin,pos,bd,sz,fun p hp => sup p (fun h => hp ?_),mv⟩
  obtain ⟨l,hl,g,hg,eq⟩ := Finset.mem_image₂.mp h
  exact Finset.mem_image₂.mpr ⟨l,pool_mono _ (by omega) hl,g,hg,eq⟩

theorem rotate_cover (cov : SideCover T K A e y z x α t) :
    SideCover T K A e x y z α t := by
  let r : Side x y z → Side y z x := fun j =>
    ⟨![2,0,1] j.val,by obtain ⟨i,h⟩ := j; fin_cases i <;> exact h⟩
  refine cover_reindex r ?_ ?_ (fun _ => (tricolor_rotate _ _ _).mp) le_rfl cov
  · rintro ⟨i,h⟩
    fin_cases i
    · exact ⟨⟨1,h⟩,rfl⟩
    · exact ⟨⟨2,h⟩,rfl⟩
    exact ⟨⟨0,h⟩,rfl⟩
  rintro ⟨i,h⟩
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem three_cover (good : Good x y z) (inc : e ≤ v)
    (cov : Covered T K A e (rowEvent T x y z) (threeM x y z) (threeC x y z) α t) :
    SideCover T K A v x y z α t := by
  refine cover_reindex (fun i : Side x y z => i.val) ?_ (fun _ => ⟨rfl,rfl⟩)
    (fun _ h => h) inc cov
  intro i
  fin_cases i
  · exact ⟨⟨0,good.zy.symm⟩,rfl⟩
  · exact ⟨⟨1,good.xz.symm⟩,rfl⟩
  exact ⟨⟨2,good.xy⟩,rfl⟩

theorem flat_cover (p : Flat x y z)
    (cov : Covered T K A e (rowEvent T x y z)
      ![sideM y x,sideM z x] ![sideC y x,sideC z x] α t) :
    SideCover T K A e x y z α t := by
  let r : Side x y z → Fin 2 := fun j => ![0,1,0] j.val
  refine cover_reindex r ?_ ?_ (fun _ h => h) le_rfl cov
  · intro i
    fin_cases i
    · exact ⟨⟨2,p.out⟩,rfl⟩
    exact ⟨⟨1,show z.1 ≠ x.1 by rw [p.row]; exact p.out.symm⟩,rfl⟩
  rintro ⟨i,h⟩
  fin_cases i
  · exact False.elim ((show y.1 ≠ z.1 from h) p.row.symm)
  · exact ⟨rfl,rfl⟩
  exact ⟨sideM_rev x y,sideC_rev x y p.out⟩

theorem horizontal_sides_at (K : Size)
    (big : primeP ≤ A) (base : scalarBound primeP ≤ A)
    (p : Flat x y z) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (ha : 0 < α) (ha1 : α ≤ 1) (he : 0 < η)
    (tol : (driftRate α η)⁻¹ ≤ A)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 1 K A + 3*u + 30 ≤ d) :
    SideCover T K A (H 1 K A + 3*u + 22) x y z α (η/4) := by
  have small := p.depth hx hy hz
  have room : H 1 K A + 3 + 3*(u+2) + 16 ≤ d := by omega
  have norm := horizontal_sides K big base ha ha1 he tol
    (frame_tests small room test) (frame_size small room expanded) le_rfl
  apply flat_cover p
  refine frame_cover small (by omega) ?_ p.conjugate norm
  intro i hi
  rw [baseEvent,frame_colors,frame_colors,frame_colors,p.at_zero,p.at_one,p.at_X]
  exact (tricolor_rotate _ _ _).mp hi

theorem det_rotate (h : det x y z ≠ 0) : det y z x ≠ 0 := by
  rw [show det y z x = det x y z by unfold det; ring]
  exact h

theorem triangle_sides (K : Size)
    (big : primeP ≤ A) (degree : primeP ≤ u+4)
    (base : scalarBound (u+4) ≤ A) (flat : scalarBound primeP ≤ A) (input : u ≤ A)
    (noncol : det x y z ≠ 0)
    (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (ha : 0 < α) (ha1 : α ≤ 1) (he : 0 < η)
    (tol : (driftRate α η)⁻¹ ≤ A)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 1 K A + 3*u + 30 ≤ d) :
    SideCover T K A (H 1 K A + 3*u + 22) x y z α (η/4) := by
  by_cases yz : z.1 = y.1
  · exact horizontal_sides_at K big flat (flat_of_det yz noncol) hx hy hz
      ha ha1 he tol test expanded lim
  by_cases zx : x.1 = z.1
  · exact rotate_cover (horizontal_sides_at K big flat (flat_of_det zx (det_rotate noncol))
      hy hz hx ha ha1 he tol test expanded lim)
  by_cases xy : x.1 = y.1
  · exact rotate_cover (rotate_cover (horizontal_sides_at K big flat
      (flat_of_det xy.symm (det_rotate (det_rotate noncol)))
      hz hx hy ha ha1 he tol test expanded lim))
  have good := Good.of_det xy zx yz noncol
  exact three_cover good (by omega)
    (three_slope_sides K big degree base input good hx hy hz ha ha1 he tol
      test expanded (by omega))

#print axioms horizontal_sides_at
#print axioms triangle_sides
end ConcreteF.Pencil
