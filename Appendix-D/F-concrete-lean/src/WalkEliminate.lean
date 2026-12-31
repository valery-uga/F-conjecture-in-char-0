import WalkImpossible

/-! A complete per-record estimate using only the third call and the original table hypotheses. -/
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
variable {J : ℕ}

theorem eliminate (core : Nested T) (big : primeP ≤ x) (xu : seed x ≤ u)
    (low : jump 1011 u ≤ b) (br : b ≤ r) (room : jump 5000 r ≤ n) (paid : n ≤ actionDepth)
    (a : Call T x (baseShift 0) r n (commonLevel (seed x)) (45*loss (seed x)) (2*loss b))
    (v : Record M L d) (cfg : Path s₀ M L N) (hs : Short d s₀)
    (mu : M ≤ u) (lu : L ≤ u) (du : d+13 ≤ u) (high : jump 5000 r ≤ D)
    (depth : D+10 ≤ actionDepth)
    (on : ∀ i, A i → childAt T x i) (cover : ∀ i, A i → a.covered ν i)
    (fix : ∀ i, A i → fixed s₀ (T.colors i)) (occ : ∀ i, A i → v.occurs s₀ (T.colors i))
    (all : ∀ i, A i → ActiveBall (T.colors i) s₀ D L M) :
    mass T.wt A ≤ 36*loss u := by
  have hu := big.trans (((jump 40).grows _).trans xu)
  have sm := (Walk.chart_small hs v.short).mono du
  have cols (i) (h : A i) : colors (T.colors i) := Regular.cover_base _ _ _ (on _ h)
  have reg (i) (h : A i) := weak cfg v hs du (cols i h) (fix i h) (occ i h)
  obtain ⟨w,rw,kw,⟨f⟩⟩ := obtain_joint core big xu low br room paid a sm on cover reg
  have late : count u ≤ r := (jump_order (by decide : 500 ≤ 1011) _).trans (low.trans br)
  have uw := ((jump 500).grows _).trans (late.trans rw)
  have size : Sizes M L d (count u) w :=
    ⟨hu.trans uw,mu.trans uw,cfg.lm,lu.trans uw,(by omega : d+3 ≤ u).trans uw,late.trans rw⟩
  have cap' : cap w ≤ D :=
    ((jump 40).mono (((jump 3000).grows _).trans kw)).trans
      ((jump_comp (by decide : 40 < 5000) (by decide : 4110 < 5000)).trans high)
  exact joint_bound core.env.charts.core hu late size v hs cap' depth f cols occ all

#print axioms eliminate
end ConcreteF.Windows.Arch.Walk

