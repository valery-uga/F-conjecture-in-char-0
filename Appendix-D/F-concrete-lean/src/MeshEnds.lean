import GridActive

/-! The two endpoint identities. The outer partner is an affine perturbation of X. -/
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
namespace ConcreteF.Windows.Arch.Mesh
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

def bit (y : Bool) : ℚ := if y then 1 else 0
def slope (M : ℕ) (y : Bool) (z : ℚ) := (z+bit y-1)/((M:ℚ)-bit y)
def endPt (s : ℚ) (M : ℕ) (y : Bool) (z : ℚ) : R :=
  W s + (slope M y z:R) * (W s - (bit y:R))

theorem first_end (s : ℚ) :
    tested 0 (-s) (-s*s) 1 = Dom.mark s (1+s) := by
  rw [mark_eq]
  change line 0 (-s) (-s*s)/(W 0-1) = _
  simp only [W,line,Rat.cast_zero,Rat.cast_one,Rat.cast_neg,Rat.cast_mul,Rat.cast_add,add_zero]
  rw [show X+(s:R)-(1+(s:R)) = X-1 by ring]
  ring

theorem last_end (s : ℚ) (M : ℕ) (y : Bool) (z : ℚ) :
    tested 0 (slope M y z) (s+slope M y z*(s-bit y)) 0 = endPt s M y z := by
  change W 0 + line 0 _ _ = _
  simp only [line,endPt,W,Rat.cast_zero,Rat.cast_add,Rat.cast_mul,Rat.cast_sub]
  ring

theorem test_w (s : ℚ) : tested 0 0 s 0 = W s := by simp [tested,line,W]

theorem test_s (s : ℚ) : tested 0 s (-s) 1 = (s:R) := by
  have h := w_one 0
  simp [W] at h
  simp [tested,line,W]
  field_simp
  ring

theorem test_one (s : ℚ) : tested 0 s 0 2 = 1+(s:R) := by
  simp [tested,line,W,RatFunc.X_ne_zero]

theorem end_quartet (s : ℚ) (hm : (1:ℚ) < M) (y : Bool) (z : ℚ) :
    (endPt s M y z - (bit y:R)) * (Dom.mark s M - (z:R)) =
      C (((1-(M:ℚ)-z)/(1-M-bit y):ℚ):Ground) *
        (endPt s M y z-(z:R)) * (Dom.mark s M-(bit y:R)) := by
  have hw := w_sub s M
  rw [Rat.cast_natCast] at hw
  have h : (M:R) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hm).ne'
  have h1 : (M:R)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne')
  have h2 : (1:R)-M ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne)
  rw [mark_eq,map_ratCast]
  cases y <;> simp [endPt,slope,bit] <;> field_simp <;> ring

#print axioms end_quartet
end ConcreteF.Windows.Arch.Mesh

