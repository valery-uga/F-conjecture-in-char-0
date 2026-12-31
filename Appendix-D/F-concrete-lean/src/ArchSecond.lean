import ArchPath

/-! The second horizontal call uses the translated variable. Its precision is set from the first width. -/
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
namespace ConcreteF.Windows.Arch.Assembly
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

variable {Y : ℕ} {o : Initial.Offer T x} {ι : Fin 2}

abbrev Second (T : Table Ground) (r w : ℕ) :=
  Call T (translatedAt r+2) (baseShift ((shiftQ r):Ground)) w (timeTwo w)
    (commonLevel (seed (translatedAt r))) (45*loss (seed (translatedAt r))) (2*loss (budgetTwo r))

theorem shift_at (big : primeP ≤ r) : Short (translatedAt r) (shiftQ r) :=
  (shift_short r).mono (cushion big (by decide : 30 < 40) le_rfl (by decide))

theorem second_low (r : ℕ) :
    jump 1011 (seed (translatedAt r)) ≤ budgetTwo r :=
  ((jump 1011).mono (jump_twice 40 _)).trans (jump_comp (by decide) (by decide))

theorem second_result (core : Nested T) (big : primeP ≤ r)
    (room : timeOne r ≤ actionDepth) (ν : InfinitePlace Ground) :
    ∃ w, budgetTwo r ≤ w ∧ timeTwo w ≤ timeOne r ∧
    ∃ a : Second T r w,
      Quiet T (a.good ν) (shiftQ r) (aperture w) (testCap 300000 w) (loss (accuracyTwo r)) := by
  have high : primeP ≤ translatedAt r := big.trans ((jump 40).grows _)
  have p : primeP ≤ translatedAt r+2 := high.trans (Nat.le_add_right _ 2)
  have pre : translatedAt r+2+2 ≤ seed (translatedAt r) :=
    cushion high (by decide : 0 < 40) ((jump 0).grows _) (by decide : 4 ≤ 100)
  have hs := (shift_at big).mono (Nat.le_add_right _ 2)
  have rate : matchAt (seed (translatedAt r)) ≤ accuracyTwo r :=
    ((jump 600).mono (jump_twice 40 _)).trans (jump_comp (by decide) (by decide))
  have early : jump 1100 (accuracyTwo r) ≤ budgetTwo r := jump_comp (by decide) (by decide)
  have size : translatedAt r+2+17 ≤ budgetTwo r :=
    cushion big (by decide : 40 < 1300) le_rfl (by decide : 2+17 ≤ 100)
  have lim := second_clock r
  obtain ⟨w,bw,paid,⟨a⟩⟩ := call core (small_baseShift hs.cast) p pre (second_low r)
    300000 (lim.trans room)
  have hw := big.trans (((jump 1300).grows _).trans bw)
  have obs := a.observe core.env.charts.core (high.trans ((jump 40).grows _)) rate early bw hs.cast
    (size.trans bw) (paid.trans (lim.trans room)) ν
  exact ⟨w,bw,paid.trans lim,a,quiet hw obs⟩

theorem eligible_colors (i : T.Active) (on : eligible T p (baseShift (s₀:Ground)) i) :
    tricolor (T.colors i 0) (T.colors i 1) (T.colors i (W s₀)) := by
  have eq := Regular.cover_base _ _ _ on
  change tricolor ((frame T _).colors (frameRow T _ i) 0)
    ((frame T _).colors (frameRow T _ i) 1) ((frame T _).colors (frameRow T _ i) X) at eq
  rw [frame_colors,frame_colors,frame_colors,shift_X,var_eq] at eq
  simpa only [baseShift_apply,map_zero,map_one] using eq

#print axioms second_result
end ConcreteF.Windows.Arch.Assembly

