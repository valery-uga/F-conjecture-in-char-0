import GridPole

/-! A moving pole arises as the fourth point of a quartet with three testable points. -/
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
namespace ConcreteF.Windows.Arch.Dom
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
open NumberField ConcreteF.CRT
variable {D L M N : ℕ} {i : ℤ}

open scoped BigOperators
variable {k : ℚ} {z₀ : Pair} {m' : ℕ}

variable {S U V : Pair} {t₀ c₀ c₁ y₀ z₀' : ℚ}

def curve (c : ℚ) : Fin 3 → ℚ := ![1,c-1,c]
def offset (U : Pair) : Fin 3 → Pair := ![(0,U.1),(U.1,U.2-U.1),U]
def imagePt (c : ℚ) (U V : Pair) (k : Fin 3) := shiftBy (curve c k) (offset U k) V
def readAt (s c : ℚ) (U V : Pair) (k : Fin 3) :=
  tested s (imagePt c U V k).1 (imagePt c U V k).2 k

theorem quartet_formula {Y Z T₀ C₀ : R}
    (h0 : Y ≠ 0) (h1 : Y-1 ≠ 0) (hc : Y-C₀ ≠ 0) (ne : C₀-1 ≠ 0) :
    (Z+T₀/(Y-C₀)-(Z+T₀/Y))*(Z-(Z+T₀/(Y-1))) =
      (C₀/(C₀-1))*(Z+T₀/(Y-C₀)-(Z+T₀/(Y-1)))*(Z-(Z+T₀/Y)) := by
  field_simp
  ring

theorem activity_quartet (s c : ℚ) (U V : Pair) (hc : 1 < c) :
    (perturb s c U-readAt s c U V 2)*(readAt s c U V 0-readAt s c U V 1) =
      C ((c/(c-1):ℚ):Ground)*(perturb s c U-readAt s c U V 1)*
      (readAt s c U V 0-readAt s c U V 2) := by
  let Z := W s + (U.1:R) - line s V.1 V.2
  let T₀ := W s * (1-W s) + (U.2:R) + (W s-c)*line s V.1 V.2
  have f : readAt s c U V 0 = Z := by
    simp [readAt,tested,imagePt,curve,offset,shiftBy,line,Z]
    ring
  have a : readAt s c U V 2 = Z + T₀ / W s := by
    have h := w_ne s
    simp [readAt,tested,imagePt,curve,offset,shiftBy,Z,T₀,line]
    field_simp
    ring
  have b : readAt s c U V 1 = Z + T₀ / (W s-1) := by
    have h := w_one s
    simp [readAt,tested,imagePt,curve,offset,shiftBy,Z,T₀,line]
    field_simp
    ring
  have g : perturb s c U = Z + T₀ / (W s-c) := by
    have h := w_sub s c
    rw [proj_eq]
    unfold Z T₀
    field_simp
    ring
  have ne : (c:R)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hc.ne')
  rw [f,a,b,g,map_ratCast,Rat.cast_div,Rat.cast_sub,Rat.cast_one]
  exact quartet_formula (w_ne s) (w_one s) (w_sub s c) ne

#print axioms activity_quartet
end ConcreteF.Windows.Arch.Dom

