import MeshStep

/-! Each ordered edge and pair of constants supplies one fixed potential disagreement. -/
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

variable {c₀ c₁ : ℚ} {j₀ : Bool}

structure Record (M L d : ℕ) where
  pole : ℚ
  shift : Dom.Pair
  side : Bool
  legal : Dom.Range M pole
  short : Short d pole
  coef : Light d shift
  close : Fits (radius L/100) shift

def Record.occurs (r : Record M L d) (s : ℚ) (χ : R → Fin 4) :=
  χ (Dom.mark s r.pole) = χ X ∧ χ (Dom.perturb s r.pole r.shift) = χ (bit r.side:R)

def start (s : ℚ) (M N : ℕ) (i : Fin N) (back : Bool) :=
  node s M N (if back then i.val+1 else i.val)

abbrev Index (N : ℕ) (Z : Finset ℚ) := Fin N × Bool × Bool × ↥Z

structure Data (s : ℚ) (M L N d : ℕ) (Z : Finset ℚ) : Prop where
  path : Path s M L N
  short : Short d s
  mn : M ≤ d
  nn : N ≤ d
  zs : ∀ z ∈ Z, Short d z
  zm : ∀ z ∈ Z, |z| ≤ M

namespace Data
variable (u₀ : Data s₀ M L N d Z)
include u₀

theorem in_range (i : Fin N) (back : Bool) : Dom.Range M (start s₀ M N i back) :=
  u₀.path.within (by split <;> omega)

theorem step (i : Fin N) (back : Bool) :
    |start s₀ M N i (!back) - start s₀ M N i back| ≤ (M:ℚ)/N := by
  cases back
  · exact u₀.path.step_bound _
  rw [abs_sub_comm]
  exact u₀.path.step_bound _

theorem depth (i : Fin N) (back : Bool) : Short (d+4) (start s₀ M N i back) :=
  Path.left_short u₀.short u₀.mn u₀.nn (by split <;> omega)

def record (u₀ : Data s₀ M L N d Z) (j : Index N Z) : Record M L (d+9) where
  pole := start s₀ M N j.1 (!j.2.1)
  shift := offsetAt (start s₀ M N j.1 j.2.1) (start s₀ M N j.1 (!j.2.1))
    j.2.2.1 j.2.2.2.val
  side := j.2.2.1
  legal := u₀.in_range _ _
  short := (u₀.depth _ _).mono (by omega)
  coef := offset_short (u₀.depth _ _) (u₀.depth _ _)
    ((u₀.zs _ j.2.2.2.property).mono (Nat.le_add_right _ 4)) _
  close := step_size u₀.path (u₀.in_range _ _) (u₀.in_range _ _) (u₀.step _ _) (u₀.zm _ j.2.2.2.property) _

end Data

theorem index_size (bound : Z.card ≤ d) (le : N ≤ d) :
    Fintype.card (Index N Z) ≤ 4*d*d := by
  simp only [Index,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
  exact (Nat.mul_le_mul le (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 bound))).trans_eq (by ring)

theorem Record.allowed (r : Record M L d) (le : d ≤ n) : Allowed n L M r.pole r.shift :=
  ⟨r.legal,r.short.mono le,r.coef.mono le,
    (r.close.1.trans (div_le_self (inv_nonneg.mpr (Nat.cast_nonneg _)) (by norm_num))),
    r.close.2.trans (div_le_self (inv_nonneg.mpr (Nat.cast_nonneg _)) (by norm_num))⟩

#print axioms index_size
end ConcreteF.Windows.Arch.Mesh

