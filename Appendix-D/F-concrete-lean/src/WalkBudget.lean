import WalkDirected

/-! The recurrence length is fixed before choosing the two sampling denominators. -/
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

def count (u : ℕ) := jump 500 u
theorem return_budget (big : primeP ≤ u) (late : count u ≤ r) :
    (2*loss r + (Real.sqrt (count u:ℝ))⁻¹)^2 / (poleLevel u)^2 ≤ loss u := by
  let v := jump 200 (jump 29 u)
  have uv : u ≤ v := ((jump 29).grows _).trans ((jump 200).grows _)
  have hv := big.trans uv
  have a : v ≤ jump 201 u := jump_comp (by decide) (by decide)
  have price : P v ≤ count u :=
    (P_le_jump 0 _).trans (((jump 0).mono a).trans (jump_comp (by decide) (by decide)))
  have p3 := (Row.Sc.pow_le_P (p100 hv) (by decide : 3 ≤ 125)).trans (price.trans late)
  have p6 := (Row.Sc.pow_le_P (p100 hv) (by decide : 6 ≤ 125)).trans price
  have hi : (100:ℝ) ≤ v := by exact_mod_cast p100 hv
  have vp : 0 < (v:ℝ) := by linarith only [hi]
  have den : 0 < (v:ℝ)^3 := by positivity
  have a1 : loss r ≤ ((v:ℝ)^3)⁻¹ := inv_anti₀ den (by exact_mod_cast p3)
  have a2 : (Real.sqrt (count u:ℝ))⁻¹ ≤ ((v:ℝ)^3)⁻¹ := by
    apply inv_anti₀ den
    rw [Real.le_sqrt den.le (Nat.cast_nonneg _),← pow_mul]
    exact_mod_cast p6
  have h1 : 2*loss r + (Real.sqrt (count u:ℝ))⁻¹ ≤ 3*((v:ℝ)^3)⁻¹ := by
    linarith only [a1,a2]
  have h2 := pow_le_pow_left₀ (by unfold loss; positivity) h1 2
  refine (div_le_div_of_nonneg_right h2 (sq_nonneg _)).trans ?_
  refine le_trans ?_ (show loss v ≤ loss u from WordEst.inv_mono (p100 big) uv)
  change _ / ((v:ℝ)⁻¹)^2 ≤ (v:ℝ)⁻¹
  field_simp
  linarith only [hi,le_self_pow₀ (by linarith only [hi] : (1:ℝ) ≤ v) (by decide : (3:ℕ) ≠ 0)]

theorem Joint.motion (a : Joint T A s₀ c₀ u r w ν)
    (h : Light (jump 3000 w) U) (bound : Fits (radius w) U) :
    rootNorm T (shift T (translation (project s₀ c₀ U)) a.f - a.f) ≤ 2*loss r := by
  have mem (z : ℚ) (hz : Short (jump 3000 w) z) (nz : |z| ≤ radius w) :
      (z:Ground) ∈ Signed.addWin {Sum.inl ν} (loss w) (jump 3000 w) := by
    refine Signed.mem_addWin.mpr ⟨hz.cast,?_⟩
    intro b hb
    rw [Finset.mem_singleton.mp hb]
    exact arch_norm ν nz
  have eq : translation (project s₀ c₀ U) = Row.motion 1 (U.1:Ground) *
      Row.motion (Walk.poleDir s₀ c₀) (U.2:Ground) := by
    simp only [project,Row.motion,map_ratCast,mul_one,Walk.poleDir,←translation_add]
    congr 1
    ring
  rw [eq,two_mul]
  exact (drift_mul a.finite _ _).trans (add_le_add
    (a.axis _ (mem _ h.1 bound.1)) (a.pole _ (mem _ h.2 bound.2)))

#print axioms return_budget
end ConcreteF.Windows.Arch.Walk

