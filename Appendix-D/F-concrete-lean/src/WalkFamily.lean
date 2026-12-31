import WalkWeak

/-! Complete a weak certificate and transport the two affine translation estimates back to the original table. -/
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
variable {c₀ c₁ : ℚ} {U V : Dom.Pair}
open JointWindow (Across)

def poleLevel (u : ℕ) := highLevel (jump 29 u)

structure Duo (T : Table Ground) (A : T.Active → Prop) (s c : ℚ) (u r w : ℕ) where
  f : ↥(sites w) → T.Point → ℝ
  axis : placed T 1 w (jump 3000 w) w (loss r) f
  pole : placed T (Walk.poleDir s c) w (jump 3000 w) w (loss r) f
  miss : mass T.wt (emptyAt T A f (poleLevel u)) ≤ 3*loss u

theorem double_family (core : Nested T) (big : primeP ≤ u) (low : jump 1011 u ≤ r)
    (hm : small omegaK u (chartOf s₀ c₀))
    (room : jump 4110 r ≤ actionDepth)
    (weak : ∀ i, A i → Weak (plane u) (T.colors i ∘ chartOf s₀ c₀)) :
    ∃ w, r ≤ w ∧ jump 3000 w ≤ jump 4110 r ∧ Nonempty (Duo T A s₀ c₀ u r w) := by
  let m := chartOf s₀ c₀
  have cap := ((jump 4110).grows _).trans room
  have up := (jump 29).grows u
  have early : jump 107 (jump 29 u) ≤ r := (jump_comp (by decide) (by decide)).trans low
  have paid := ((jump 107).grows _).trans (early.trans cap)
  have sm := hm.mono (up.trans paid)
  have bad := LinearChild.complete core.env.charts.core big hm (le_refl (jump 29 u)) paid
  obtain ⟨w,rw,kw,⟨a⟩⟩ := Regular.affine (core.change m sm) 3000 (big.trans up) le_rfl
    early (le_refl (loss r)) room
  let B := fun i => Cert (plane (jump 29 u)) (T.colors i ∘ m)
  have event (i) (v : B i) : Cert (plane (jump 29 u)) ((frame T m).colors (frameRow T m i)) := by
    rw [show (frame T m).colors (frameRow T m i) = T.colors i ∘ m from funext (frame_colors _ _ i)]
    exact v
  have ex := (frame_coverage event).trans a.cover
  have axis' := chart_placed X a.linear
  rw [chart_X] at axis'
  have pole := chart_placed 1 a.const
  have eq : m 1 = Walk.poleDir s₀ c₀ := by simpa [m] using chart_const s₀ c₀ 1
  rw [show chartOf s₀ c₀ 1 = _ from eq] at pole
  have inv : loss (jump 29 u) ≤ loss u := WordEst.inv_mono (p100 big) up
  refine ⟨w,rw,kw,⟨⟨_,axis',pole,?_⟩⟩⟩
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn bad ex).trans (by linarith only [inv]))
  rintro i ⟨on,no⟩
  by_cases h : B i
  · exact .inr ⟨h,no⟩
  exact .inl ⟨weak _ on,h⟩

#print axioms double_family
end ConcreteF.Windows.Arch.Walk

