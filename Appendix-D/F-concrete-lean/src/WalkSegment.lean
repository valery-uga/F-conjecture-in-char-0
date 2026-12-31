import WalkLines

/-! A synchronized finite segment has no transition between the two endpoint colors. -/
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

def fraction (j N : ℕ) : ℚ := (j:ℚ)/N

theorem segment {S : Finset R} (law : LinesOn S χ) (x y a : R)
    (h b : ℚ) (hn : 0 < N) (eq : (1-h)/(N:ℚ)+h*b = 0)
    (col : tricolor (χ x) (χ y) (χ a))
    (ma : a ∈ S)
    (retA : a+(b:R)*(y-x) ∈ S ∧ χ (a+(b:R)*(y-x)) = χ a)
    (retX : x+(h:R)*(a-x) ∈ S ∧ χ (x+(h:R)*(a-x)) = χ x)
    (retY : y+(h:R)*(a-x) ∈ S ∧ χ (y+(h:R)*(a-x)) = χ y)
    (points : ∀ j ≤ N, toward x y (fraction j N) ∈ S ∧ χ (toward x y (fraction j N)) ≠ 0)
    (links : ∀ j < N, toward (toward x y (fraction j N)) a h ∈ S ∧
      χ (toward (toward x y (fraction j N)) a h) ≠ 0) : False := by
  let z := fun j => toward x y (fraction j N)
  have first : z 0 = x := by simp [z,toward,fraction]
  have last : z N = y := by simp [z,toward,fraction,hn.ne']
  have mx : x ∈ S := first ▸ (points 0 (Nat.zero_le _)).1
  have my : y ∈ S := last ▸ (points N le_rfl).1
  have diff : χ y ≠ χ x := by
    have e : ∀ a b c, tricolor a b c → b ≠ a := by decide +kernel
    exact e _ _ _ col
  obtain ⟨j,lo,hi⟩ := crossing (fun k => χ (z k) ≠ χ x)
    (by rw [first]; simp) (by rwa [last])
  have l : χ (z j.val) = χ x := not_ne_iff.mp lo
  have r : χ (z (j.val+1)) = χ y :=
    (color_choice col (points _ j.isLt).2
      (toward_line law mx my (points _ j.isLt).1)).resolve_left hi
  have step : (1-h)*(fraction (j.val+1) N - fraction j.val N)+h*b = 0 := by
    rw [fraction,fraction,Nat.cast_add,Nat.cast_one,←sub_div,add_sub_cancel_left,mul_one_div]
    exact eq
  have pair := links j.val j.isLt
  apply no_transition col pair.2
  · have mv := toward_line law (points _ j.isLt.le).1 ma pair.1
    rwa [show χ (toward x y (fraction j.val N)) = _ from l] at mv
  · have shift := linked x y a step
    have mv := toward_line law (points _ j.isLt).1 retA.1 (shift ▸ pair.1)
    rw [←shift,retA.2,show χ (toward x y (fraction (j.val+1) N)) = _ from r] at mv
    exact mv
  have shift := shifted x y a (fraction j.val N) h
  have mv := toward_line law retX.1 retY.1 (shift ▸ pair.1)
  rw [←shift,retX.2,retY.2] at mv
  exact mv

#print axioms segment
end ConcreteF.Windows.Arch.Walk

