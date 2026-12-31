import MeshCross

/-! The pole frame interchanges the constant and linear translation directions. -/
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
namespace ConcreteF.Windows.Arch.Walk
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}
variable {a e z h s₀ : ℚ}
open NumberField ConcreteF.CRT ConcreteF.Windows.Arch.Dom
variable {D L M N : ℕ} {i : ℤ}

open scoped BigOperators
variable {k : ℚ} {z₀ : Pair} {m' : ℕ}

variable {f g : ℚ} {χ : R → Fin 4} {Z : Finset ℚ}
variable {l S : ℕ}
open Mesh
open RationalSections.LabelHeight (runs lin sub_const)
open ConcreteF.SecondChart (sec timesX)
variable {c₀ c₁ : ℚ} {U V : Dom.Pair} {ν : InfinitePlace Ground}

def chartOf (s c : ℚ) : Posn Ground := baseShift ((s-c:ℚ):Ground) * timesX⁻¹
def poleDir (s c : ℚ) : R := 1/(W s-c)
def affinePt (U : Dom.Pair) := lin (U.1:Ground) (U.2:Ground)

theorem chart_small (hs : Short d s₀) (hc : Short d c₀) :
    small omegaK (d+13) (chartOf s₀ c₀) :=
  ((small_baseShift (hs.sub hc).cast).mul (SecondChart.small_timesX omegaK 0).inv).mono (by omega)

theorem chart_eq (s c : ℚ) (f : R) :
    chartOf s c f = baseShift ((s-c:ℚ):Ground) f / (W s-c) := by
  rw [chartOf,Equiv.Perm.mul_apply,inv_X,baseShift_apply,map_div₀]
  have h := shift_X ((s-c:ℚ):Ground)
  rw [baseShift_apply,variableAt,map_ratCast,show ((s-c:ℚ):R) = (s:R)-c by rw [Rat.cast_sub],←add_sub_assoc] at h
  rw [h,baseShift_apply,W]

theorem chart_const (s c : ℚ) (z : Ground) :
    chartOf s c (C z) = C z * poleDir s c := by
  rw [chart_eq,baseShift_apply,sub_const,poleDir]; ring

theorem chart_linear (s c : ℚ) (U : Dom.Pair) :
    chartOf s c (affinePt U) = project s c U := by
  rw [chart_eq,baseShift_apply,affinePt,lin,map_add,map_mul,sub_const,sub_const,map_ratCast,map_ratCast]
  have h := shift_X ((s-c:ℚ):Ground)
  rw [baseShift_apply,variableAt,map_ratCast,show ((s-c:ℚ):R) = (s:R)-c by rw [Rat.cast_sub],←add_sub_assoc] at h
  rw [h,project,W,add_div]
  have hn := w_sub s c
  unfold W at hn
  rw [mul_div_cancel_right₀ _ hn]

theorem chart_X (s c : ℚ) : chartOf s c X = 1 := by
  rw [chartOf,Equiv.Perm.mul_apply,inv_X,div_self RatFunc.X_ne_zero,baseShift_apply,map_one]

theorem chart_move (s c : ℚ) (h : R) (a : Ground) :
    chartOf s c * Row.motion h a = Row.motion (chartOf s c h) a * chartOf s c := by
  ext1 t
  simp only [Equiv.Perm.mul_apply,Row.motion,translation_apply,chart_eq,baseShift_apply,
    map_add,map_mul,sub_const]
  ring

theorem chart_placed {f : ↥(sites x) → (frame T (chartOf s₀ c₀)).Point → ℝ}
    (h : R) (a : placed (frame T (chartOf s₀ c₀)) h x n w η f) :
    placed T (chartOf s₀ c₀ h) x n w η (fromFrame T (chartOf s₀ c₀) f) := by
  refine frame_family a ?_
  intro i g hg
  obtain ⟨z,mem,win,rfl⟩ := (placeShifts_mem _ _).mp hg
  exact ⟨_,(placeShifts_mem _ _).mpr ⟨z,mem,win,rfl⟩,chart_move _ _ _ _⟩

#print axioms chart_placed
end ConcreteF.Windows.Arch.Walk

