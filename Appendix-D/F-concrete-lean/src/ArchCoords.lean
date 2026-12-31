import ArchTranslate

/-! Explicit images of the three linear perturbations in the variable w. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}

open ConcreteF.SecondChart (timesX seen_three)
open RationalSections.LabelHeight (sub_const sub_var lin)

theorem inv_X (z : RatFunc Ground) : timesX⁻¹ z = z/X := by
  apply timesX.injective
  rw [show timesX (timesX⁻¹ z) = z from timesX.apply_symm_apply z,SecondChart.timesX_apply,
    mul_div_cancel₀ _ RatFunc.X_ne_zero]

theorem east_at (c a b : Ground) :
    chartAt (baseShift c) 2 (X + lin a b) =
      1 + (C a*variableAt c + C b)/variableAt c := by
  change baseShift c (timesX⁻¹ (X+lin a b)) = _
  rw [inv_X,add_div,div_self RatFunc.X_ne_zero]
  have h := shift_X c
  rw [baseShift_apply] at h ⊢
  rw [lin,map_add,map_one,map_div₀,map_add,map_mul,sub_const,sub_const,h]

theorem west_at (c a b : Ground) :
    chartAt (baseShift c) 1 (X + lin (-a) (a+b)) =
      (C a*variableAt c + C b)/(variableAt c - 1) := by
  change baseShift c (flip (timesX⁻¹ (X + lin (-a) (a+b)))) = _
  rw [inv_X,add_div,div_self RatFunc.X_ne_zero,flip_apply,map_add,map_one,map_div₀,lin,
    map_add,map_mul,sub_const,sub_const,sub_var]
  have h := shift_X c
  rw [baseShift_apply] at h ⊢
  simp only [Units.val_neg,Units.val_one,map_neg,map_one,map_add,map_sub,map_mul,map_div₀,sub_const,h]
  rw [show -1*variableAt c+1 = -(variableAt c-1) by ring,div_neg]
  rw [show -C a * -(variableAt c-1)+(C a+C b) = C a*variableAt c+C b by ring]
  ring

theorem main_at (c a b : Ground) :
    chartAt (baseShift c) 0 (X + lin a b) =
      variableAt c + (C a*variableAt c+C b) := by
  change baseShift c (X+lin a b) = _
  have h := shift_X c
  rw [baseShift_apply] at h ⊢
  rw [lin,map_add,map_add,map_mul,sub_const,sub_const,h]

theorem tri_at (i : T.Active) (h : eligible T p (baseShift c) i) (k : Fin 3) :
    tricolor (T.colors i (chartAt (baseShift c) k X)) (T.colors i (chartAt (baseShift c) k 0))
      (T.colors i (chartAt (baseShift c) k (endpoint (Face.star k)))) := by
  let g := baseShift c
  have act := Regular.cover_base _ _ _ h
  change tricolor ((frame T g).colors (frameRow T g i) 0) ((frame T g).colors (frameRow T g i) 1)
    ((frame T g).colors (frameRow T g i) X) at act
  rw [frame_colors,frame_colors,frame_colors] at act
  have perm : ∀ a b d, tricolor a b d → tricolor d a b ∧ tricolor a b d ∧ tricolor b a d := by
    decide +kernel
  obtain ⟨f,l,r⟩ := perm _ _ _ act
  have m : (timesX : Posn Ground)⁻¹ X = 1 := by rw [inv_X,div_self RatFunc.X_ne_zero]
  have e : (timesX : Posn Ground)⁻¹ 0 = 0 := by rw [inv_X,zero_div]
  have d : (timesX : Posn Ground)⁻¹ (X^2) = X := by rw [sq,inverse_x]
  have h0 : flip 0 = 1 := by rw [flip_apply,map_zero,sub_zero]
  have h1 : flip 1 = 0 := by rw [flip_apply,map_one,sub_self]
  fin_cases k
  · exact f
  · change tricolor (T.colors i (g (flip (timesX⁻¹ X)))) (T.colors i (g (flip (timesX⁻¹ 0))))
      (T.colors i (g (flip (timesX⁻¹ (X^2)))))
    rwa [m,e,d,h1,h0,PoleWork.flip_X]
  change tricolor (T.colors i (g (timesX⁻¹ X))) (T.colors i (g (timesX⁻¹ 0)))
    (T.colors i (g (timesX⁻¹ (X^2))))
  rwa [m,e,d]

#print axioms tri_at
end ConcreteF.Windows.Arch

