import MeshColors

/-! Neighboring poles yield a linear discrepancy in the destination plane. -/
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
variable {l S : ℕ}

def change (c d : ℚ) (y : Bool) (z : ℚ) :=
  (1-bit y-z)*(d-c)/(c-bit y)
def offsetAt (c d : ℚ) (y : Bool) (z : ℚ) : Pair :=
  (change c d y z,change c d y z*(d-bit y))
def partnerAt (s c d : ℚ) (y : Bool) (z : ℚ) :=
  perturb s d (offsetAt c d y z)

theorem partner_eq (s c d : ℚ) (y : Bool) (z : ℚ) :
    partnerAt s c d y z =
      Dom.mark s d + (change c d y z:R)*(W s - (bit y:R))/(W s - (d:R)) := by
  rw [partnerAt,Dom.perturb,project_add]
  have h := w_sub s d
  simp only [Dom.mark,project,offsetAt,Rat.cast_mul,Rat.cast_sub]
  field_simp
  ring

theorem partner_line (s c d : ℚ) (y : Bool) (z : ℚ) (lo : 1 < d) :
    RationalSections.LabelHeight.runs (bit y:R) (Dom.mark s d - (bit y:R))
      (partnerAt s c d y z) := by
  refine ⟨(↑(1+change c d y z/(1-d-bit y)) : Ground),?_⟩
  have h := w_sub s d
  have hn : (1:R)-d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast lo.ne)
  have nz : (d:R) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one lo).ne'
  rw [partner_eq,mark_eq,map_ratCast]
  cases y <;> simp [bit] <;> field_simp; ring

theorem neighbor_quartet (s c d : ℚ) (y : Bool) (z : ℚ) (hc : 1 < c) (hd : 1 < d) :
    (partnerAt s c d y z - (bit y:R))*(Dom.mark s c-(z:R)) =
      C (((1-d-bit y+change c d y z)*(c-bit y)/((1-c-bit y)*(d-bit y)):ℚ):Ground)*
        (partnerAt s c d y z-(z:R))*(Dom.mark s c-(bit y:R)) := by
  have h := w_sub s d
  have h' := w_sub s c
  have h1 : (1:R)-c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hc.ne)
  have h2 : (c:R)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hc.ne')
  have h3 : (d:R)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd.ne')
  have nz : (c:R) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hc).ne'
  have nz' : (d:R) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hd).ne'
  rw [partner_eq,mark_eq,mark_eq,map_ratCast]
  cases y <;> simp [bit,change] <;> field_simp <;> ring

#print axioms neighbor_quartet
end ConcreteF.Windows.Arch.Mesh

