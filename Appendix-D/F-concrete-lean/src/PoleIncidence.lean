import PoleRayExclusion
import SupportSeed

/-!
# Affine coordinates of the supporting Hesse line

Any point that lies on the line through the two endpoints has the
coefficient given by its slope ratio. The same formula applies on the
ray through the singleton color and its two partners.
-/
open scoped Classical
open RationalSections RationalSections.Rooted RationalSections.Blocks.IntegralHesse
open RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.SecondChart
open RatFunc (C)
noncomputable section
namespace ConcreteF.ManyPole

variable {k : Type*} [Field k] {x y z j : Pt k}

theorem nonzero (h : Good x y z) (a : Good j y z) : residue h j ≠ 0 :=
  div_ne_zero (mul_ne_zero a.off (mul_ne_zero h.pole_ne h.ratio_ne)) h.off

theorem not_on (h : Good x y z) : ¬ runs (sec y) (sec z-sec y) (sec x) := by
  have v := (poleLabel_varies (pole x y z) (ratio x y z) (residue h x)).mpr (nonzero h h)
  rw [← gT_from_plane h x,gT_runs]
  exact v

theorem line_ratio (ne : z.1 ≠ y.1) (h : runs (sec y) (sec z - sec y) (sec x)) :
    sec x = sec y + C (ratio x y z)*(sec z-sec y) := by
  obtain ⟨a,e⟩ := h
  have u := congrArg (sub (1:kˣ) (1:k)) e
  simp only [sec,lin,map_add,map_sub,map_mul,sub_var,sub_const,Units.val_one,
    map_one,one_mul] at u
  have v := e
  simp only [sec,lin] at v
  have m : C (x.1-y.1) = C (a*(z.1-y.1)) := by
    rw [map_mul,map_sub,map_sub]
    linear_combination u - v
  have eq : ratio x y z = a :=
    (div_eq_iff (sub_ne_zero.mpr ne)).mpr (RatFunc.C_injective m)
  rwa [eq]

variable {ζ : k} {M : Mat3 k} {i l r : Hesse}

theorem along_line (hz : ζ^3 = 1) (nz : ζ ≠ 1) (hm : retained ζ M)
    (ne : i ≠ l) (line : ¬general i l r) :
    runs (sec (drawPt ζ M i)) (sec (drawPt ζ M l)-sec (drawPt ζ M i))
      (sec (drawPt ζ M r)) := by
  obtain ⟨D,⟨hD,hi,hl⟩,_⟩ := twelve_design.2 i l ne
  have hr := (hesse_line_general hD hi hl ne r).mp line
  let a := fun j => (drawPt ζ M j).1
  let b := fun j => (drawPt ζ M j).2
  have m := (hesse_incidence ζ hz nz a b (draw_chart hz nz hm) (draw_injective hm) D
    (twelve_design.1 _ hD).ge).mpr ⟨D,hD,by rfl⟩
  obtain ⟨t,h⟩ := hesse_meeting_ray m hi
  have secant (p : Hesse) (hp : p ∈ D) :
      sec (drawPt ζ M p) = C (a p-a i)*rayU t + sec (drawPt ζ M i) := by
    rw [←drawLabels_sec,←drawLabels_sec]
    exact (h p hp).symm
  have sl : C (a l-a i) ≠ 0 :=
    (map_ne_zero _).mpr (sub_ne_zero.mpr ((draw_injective hm).ne ne.symm))
  refine ⟨(a r-a i)/(a l-a i),?_⟩
  rw [secant r hr,secant l hl,add_sub_cancel_right,map_div₀,← mul_assoc,div_mul_cancel₀ _ sl]
  exact add_comm _ _

#print axioms not_on
#print axioms line_ratio
#print axioms along_line
end ConcreteF.ManyPole
