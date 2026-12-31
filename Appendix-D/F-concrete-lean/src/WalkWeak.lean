import WalkExits

/-! A disagreement and the two extra constant colors give the three exits required in the pole plane. -/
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

theorem weak (cfg : Path s₀ M L N) (r : Record M L d)
    (hs : Short d s₀) (le : d+13 ≤ p) (col : colors χ)
    (fix : fixed s₀ χ) (event : r.occurs s₀ χ) :
    Weak (plane p) (χ ∘ chartOf s₀ r.pole) := by
  let U := basePt r.pole
  let V := U + r.shift
  let g := chartOf s₀ r.pole
  have mu : Light p U := (bp_short r.short).mono (by omega)
  have mv : Light p V :=
    ((bp_short r.short).add (r.coef.mono (Nat.le_add_right _ 2))).mono (by omega)
  have m0 : (0:R) ∈ plane p := by simpa [axis] using axis_mem (Short.zero p)
  have mx : (X:R) ∈ plane p := by simpa [axis] using axis_mem (Short.one p)
  have h0 : g 0 = 0 := by simpa [axis] using axis_image s₀ r.pole 0
  have hx : g X = 1 := chart_X _ _
  have hu : χ (g (affinePt U)) = χ X := (congrArg χ (chart_linear _ _ U)).trans event.1
  have hv : χ (g (affinePt V)) = χ (bit r.side:R) :=
    (congrArg χ (chart_linear _ _ V)).trans event.2
  refine ⟨0,X,affinePt U,m0,mx,affine_mem mu,?_,?_,?_,?_⟩
  · rw [SecondChart.seen_three]
    change ({χ (g 0), χ (g X), χ (g (affinePt U))} : Finset (Fin 4)) = _
    rw [h0,hx,hu]
    have eq : ∀ a b c : Fin 4, tricolor a b c → ({a,b,c} : Finset (Fin 4)) = {1,2,3} := by
      decide +kernel
    exact eq _ _ _ col
  · refine ⟨_,affine_mem mv,?_,off_axis (shift_ne cfg r)⟩
    change χ (g (affinePt V)) = χ (g 0) ∨ χ (g (affinePt V)) = χ (g X)
    rw [hv,h0,hx]
    cases r.side <;> simp [Mesh.bit]
  · refine ⟨_,axis_mem (hs.mono (by omega : d ≤ p)),Or.inl ?_,?_⟩
    · change χ (g (axis s₀)) = χ (g 0)
      rw [h0,show g (axis s₀) = _ from axis_image s₀ r.pole s₀]
      exact fix.2.1
    simpa only [axis,Rat.cast_zero,zero_mul] using
      off_side (bp_ne r.legal) cfg.pos.ne
  refine ⟨_,axis_mem (((Short.one d).add hs).mono (by omega : d+1 ≤ p)),Or.inl ?_,?_⟩
  · change χ (g (axis (1+s₀))) = χ (g X)
    rw [hx,show g (axis (1+s₀)) = _ from axis_image s₀ r.pole (1+s₀),Rat.cast_add,Rat.cast_one]
    exact fix.2.2.1
  simpa only [axis,Rat.cast_one,one_mul] using
    off_side (bp_ne r.legal) (show (1:ℚ) ≠ 1+s₀ by linarith only [cfg.pos])

#print axioms weak
end ConcreteF.Windows.Arch.Walk

