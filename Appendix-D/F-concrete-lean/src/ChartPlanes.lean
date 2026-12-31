import ChartMaps

/-!
# The two affine planes and their common line

The normalized coordinates of the original plane form the pole plane.
Confinement on the original side is equivalent to the missing-color
condition on the nonconstant members of a prescribed list in that plane.
-/

open RationalSections RationalSections.LabelHeight
open scoped Classical
noncomputable section
namespace ConcreteF.SecondChart
variable {k : Type*} [Field k]
variable {x y z : k × k} (h : Good x y z)

def InPole (c : k) (R : RatFunc k) := ∃ a b, R = poleLabel c a b

def InSecond (y z : k × k) (R : RatFunc k) :=
  ∃ a b, R = sec y + (sec z-sec y) * lin a b

/-- The other chart has pole c at the meeting of y and z. -/
def residue (_h : Good x y z) (r : k × k) :=
  offset r y z * (pole x y z * ratio x y z) / offset x y z

theorem gT_from_plane (r : k × k) :
    gT h (poleLabel (pole x y z) (ratio r y z) (residue h r)) = sec r := by
  rw [gT_pole]
  have e : residue h r * offset x y z / (pole x y z * ratio x y z) =
      offset r y z := by
    rw [residue,div_mul_cancel₀ _ h.off, mul_div_cancel_right₀ _ (mul_ne_zero h.pole_ne h.ratio_ne)]
  rw [e]
  have eq : ratio r y z * ell y z = r.1-y.1 := div_mul_cancel₀ _ h.ell_ne
  have f := congrArg (RatFunc.C : k → RatFunc k) eq
  simp only [ell,map_mul,map_sub] at f
  simp only [sec,offset,lin,map_sub,map_mul]
  linear_combination RatFunc.X * f

theorem inv_section (r : k × k) :
    (gT h).symm (sec r) = poleLabel (pole x y z) (ratio r y z) (residue h r) :=
  (gT h).symm_apply_eq.mpr (gT_from_plane h r).symm

theorem gT_isSection (R : RatFunc k) :
    isSection (gT h R) ↔ InPole (pole x y z) R := by
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨_,_,(gT h).injective (e.trans (gT_from_plane h (a,b)).symm)⟩
  · rintro ⟨a,b,rfl⟩
    rw [gT_pole]
    refine ⟨y.1 + a*(z.1-y.1),y.2+a*(z.2-y.2)+b*offset x y z/(pole x y z*ratio x y z),?_⟩
    simp only [sec,lin,map_add,map_mul,map_sub]
    ring

theorem gT_inSecond (R : RatFunc k) :
    InSecond y z (gT h R) ↔ isSection R := by
  constructor
  · rintro ⟨a,b,e⟩
    let l := tauSlope x y z
    let t := tauIntercept x y z
    have h₀ : l ≠ 0 := h.tauSlope_ne
    have hl : a / l * l = a := div_mul_cancel₀ _ h₀
    refine ⟨a/l,b-(a/l)*t,(gT h).injective ?_⟩
    rw [e,gT_linear]
    have hl' := congrArg (RatFunc.C : k → RatFunc k) hl
    rw [map_mul] at hl'
    unfold tau lin
    rw [map_sub,map_mul]
    change sec y+(sec z-sec y)*(RatFunc.C a*RatFunc.X+RatFunc.C b) =
      sec y+(sec z-sec y)*(RatFunc.C (a/l)*(RatFunc.C l*RatFunc.X+RatFunc.C t) +
        (RatFunc.C b - RatFunc.C (a/l) * RatFunc.C t))
    linear_combination -(sec z-sec y) * RatFunc.X * hl'
  · rintro ⟨a,b,rfl⟩
    refine ⟨a*tauSlope x y z,a*tauIntercept x y z+b,?_⟩
    rw [gT_linear]
    simp only [tau,lin,map_add,map_mul]
    ring

theorem gT_runs (R : RatFunc k) :
    runs (sec y) (sec z-sec y) (gT h R) ↔ ∃ c : k, R = RatFunc.C c := by
  constructor
  · rintro ⟨c,e⟩
    exact ⟨c,(gT h).injective (e.trans (gT_const h c).symm)⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c,gT_const h c⟩

theorem poleLabel_varies (c a b : k) : Varies (poleLabel c a b) ↔ b ≠ 0 := by
  constructor
  · rintro p rfl
    exact p ⟨a,by simp [poleLabel]⟩
  · rintro nb ⟨d,e⟩
    have hX : (RatFunc.X : RatFunc k) - RatFunc.C c ≠ 0 :=
      sub_ne_zero.mpr (fun f => variable_varies ⟨_,f⟩)
    have t : RatFunc.C b/(RatFunc.X-RatFunc.C c) = RatFunc.C (d-a) := by
      rw [map_sub,← e,poleLabel,add_sub_cancel_left]
    rw [div_eq_iff hX] at t
    have nd : RatFunc.C (d-a) ≠ 0 := left_ne_zero_of_mul
      (show RatFunc.C (d-a)*(RatFunc.X-RatFunc.C c) ≠ 0 from
        t ▸ (map_ne_zero _).mpr nb)
    apply (variable_varies (k := k))
    refine ⟨c+b/(d-a),?_⟩
    rw [map_add,map_div₀,← sub_eq_iff_eq_add',eq_div_iff nd,mul_comm,← t]

theorem planes_intersect (R : RatFunc k) :
    isSection R ∧ InPole (pole x y z) R ↔ ∃ a : k, R = RatFunc.C a := by
  constructor
  · rintro ⟨⟨m,n,rfl⟩,⟨a,b,e⟩⟩
    have t : (RatFunc.C m * RatFunc.X + RatFunc.C n - RatFunc.C a) *
        (RatFunc.X - RatFunc.C (pole x y z)) = RatFunc.C b := by
      have hX : (RatFunc.X : RatFunc k) - RatFunc.C (pole x y z) ≠ 0 :=
        sub_ne_zero.mpr (fun f => variable_varies ⟨_,f⟩)
      rw [lin,poleLabel] at e
      rw [e,add_sub_cancel_left,div_mul_cancel₀ _ hX]
    let L : Polynomial k := Polynomial.C m * Polynomial.X + Polynomial.C n
    let P : Polynomial k :=
      (L-Polynomial.C a) * (Polynomial.X-Polynomial.C (pole x y z))
    have ep : P = Polynomial.C b := by
      apply RatFunc.algebraMap_injective k
      simpa only [P,L,map_mul,map_add,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
        using t
    have eb := congrArg (Polynomial.eval (pole x y z)) ep
    simp only [P,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
      sub_self,mul_zero] at eb
    exact ⟨a,by rw [e,←eb]; simp [poleLabel]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨⟨0,a,by simp [lin]⟩,a,0,by simp [poleLabel]⟩

include h in
theorem parent_child_common_line (R : RatFunc k) :
    isSection R ∧ InSecond y z R ↔ runs (sec y) (sec z-sec y) R := by
  obtain ⟨u,rfl⟩ := (gT h).surjective R
  rw [gT_isSection,gT_inSecond,gT_runs,and_comm,planes_intersect]

/-- Confinement, tested only on nonconstant members of a chosen pole list. -/
theorem avoids_of_confined {α : Type*} (χ : RatFunc k → α) (S : Finset (RatFunc k))
    (conf : ∀ R ∈ S, isSection R →
      (χ R = χ (sec y) ∨ χ R = χ (sec z)) → runs (sec y) (sec z-sec y) R)
    (R : RatFunc k) (hm : gT h R ∈ S) (hp : InPole (pole x y z) R)
    (nv : Varies R) :
    (χ ∘ gT h) R ≠ (χ ∘ gT h) 0 ∧ (χ ∘ gT h) R ≠ (χ ∘ gT h) 1 := by
  simp only [Function.comp_apply,gT_zero,gT_one]
  have m := conf _ hm ((gT_isSection h _).mpr hp)
  exact ⟨fun e => nv ((gT_runs h _).mp (m (.inl e))),
         fun e => nv ((gT_runs h _).mp (m (.inr e)))⟩

#print axioms inv_section
#print axioms gT_isSection
#print axioms gT_inSecond
#print axioms parent_child_common_line
#print axioms avoids_of_confined

end ConcreteF.SecondChart
