import ArchRat

/-! Three bounds stated in the rational coordinates of Note R. -/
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
namespace ConcreteF.Windows.Arch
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

open RationalSections.LabelHeight (lin)

def line (s a b : ℚ) : R := (a:R) * W s + b
def tested (s a b : ℚ) : Fin 3 → R :=
  ![W s + line s a b, line s a b / (W s - 1), 1 + line s a b / W s]
def center (s : ℚ) : Fin 3 → R := ![W s,0,1]
def disturb (a b : ℚ) : Fin 3 → R :=
  ![lin (a:Ground) b, lin (-(a:Ground)) ((a:Ground)+b), lin (a:Ground) b]

theorem at_test (s a b : ℚ) (k : Fin 3) :
    chartAt (baseShift (s:Ground)) k (X+disturb a b k) = tested s a b k := by
  fin_cases k
  · exact (main_at s a b).trans (by rw [var_eq,map_ratCast,map_ratCast]; rfl)
  · exact (west_at s a b).trans (by rw [var_eq,map_ratCast,map_ratCast]; rfl)
  exact (east_at s a b).trans (by rw [var_eq,map_ratCast,map_ratCast]; rfl)

theorem at_center (s : ℚ) (k : Fin 3) :
    chartAt (baseShift (s:Ground)) k X = center s k := by
  have h := at_test s 0 0 k
  fin_cases k <;> simpa [disturb,tested,center,line,lin] using h

def Quiet (T : Table Ground) (A : T.Active → Prop) (s : ℚ) (l d : ℕ) (ε : ℝ) :=
  ∀ (k : Fin 3) (a b : ℚ), Short d a → Short d b → |a| ≤ radius l → |b| ≤ radius l →
    mass T.wt (fun i => A i ∧ T.colors i (tested s a b k) ≠ T.colors i (center s k)) ≤ ε

theorem quiet (big : primeP ≤ x) (obs : observed T A (s₀:Ground) ν w x j) :
    Quiet T A s₀ (aperture x) (testCap j x) (loss w) := by
  intro k a b ha hb na nb
  have m := arch_norm ν na
  have n := arch_norm ν nb
  have u : 0 ≤ loss (aperture x) := inv_nonneg.mpr (Nat.cast_nonneg _)
  have l (flag : Bool) := linear_test big j flag
    (opSet_mono _ (Nat.le_succ _) ha.cast) (opSet_mono _ (Nat.le_succ _) hb.cast)
    (m.trans (by linarith only [u])) (n.trans (by linarith only [u]))
  have inBox : disturb a b k ∈ box (Face.star k) (Sum.inl ν) (jump (j+1410) x)
      ((Pack.reach x:ℝ)⁻¹/2) := by
    fin_cases k
    · exact l _
    · apply linear_test big j _ (by rw [map_neg]; exact opSet_neg ha.cast)
        (by rw [map_add]; exact opSet_add ha.cast hb.cast)
      · rw [map_neg_eq_map]; exact m.trans (by linarith only [u])
      exact ((placeNorm _).add_le _ _).trans ((add_le_add m n).trans_eq (two_mul _).symm)
    exact l _
  have z := obs k _ inBox
  simp_rw [at_test,at_center] at z
  exact z

#print axioms quiet
end ConcreteF.Windows.Arch

