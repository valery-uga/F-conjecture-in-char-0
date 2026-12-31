import WalkRepeat

/-! In the active colors, two different endpoints determine the colors allowed on their line. -/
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

def toward (x y : R) (t : ℚ) : R := x+(t:R)*(y-x)

theorem toward_line {S : Finset R} (line : LinesOn S χ) {x y : R} {t : ℚ}
    (mx : x ∈ S) (my : y ∈ S) (mt : toward x y t ∈ S) :
    ¬tricolor (χ x) (χ y) (χ (toward x y t)) :=
  line_rule line mx my mt (o:=x) (d:=y-x)
    ⟨0,by simp⟩ ⟨1,by simp⟩ ⟨(t:Ground),by rw [map_ratCast]; rfl⟩

theorem color_choice {a b c d : Fin 4} (h : tricolor a b c) (ne : d ≠ 0)
    (no : ¬tricolor a b d) : d = a ∨ d = b := by
  have e : ∀ a b c d, tricolor a b c → d ≠ 0 → ¬tricolor a b d → d = a ∨ d = b := by decide +kernel
  exact e _ _ _ _ h ne no

theorem no_transition {a b c d : Fin 4} (h : tricolor a b c) (ne : d ≠ 0)
    (one : ¬tricolor a c d) (two : ¬tricolor b c d) (three : ¬tricolor a b d) : False := by
  have e : ∀ a b c d, tricolor a b c → d ≠ 0 → ¬tricolor a c d → ¬tricolor b c d →
      ¬tricolor a b d → False := by decide +kernel
  exact e _ _ _ _ h ne one two three

theorem linked (x y a : R) {t v h b : ℚ} (eq : (1-h)*(v-t)+h*b = 0) :
    toward (toward x y t) a h = toward (toward x y v) (a+(b:R)*(y-x)) h := by
  have he : (1-(h:R))*((v:R)-t)+(h:R)*b = 0 := by exact_mod_cast eq
  unfold toward
  linear_combination (x-y)*he

theorem shifted (x y a : R) (t h : ℚ) :
    toward (toward x y t) a h =
      toward (x+(h:R)*(a-x)) (y+(h:R)*(a-x)) ((1-h)*t) := by
  simp only [toward,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
  ring

#print axioms linked
end ConcreteF.Windows.Arch.Walk

