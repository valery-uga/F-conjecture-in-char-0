import GridQuartet

/-! The three slopes and shifts qualify for the same comparison estimate. -/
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

structure Range (M : ℕ) (c : ℚ) : Prop where
  lo : 1 < c
  hi : c ≤ M
  gap : 1 ≤ (M:ℚ)*(c-1)

structure Allowed (d L M : ℕ) (c : ℚ) (U : Pair) : Prop where
  range : Range M c
  coeff : Short d c
  terms : Light d U
  val : Fits (radius L) U

def Allowed.request (a : Allowed d L M c₀ U) (k : Fin 3) : Request (d+1) L M where
  k := curve c₀ k
  b := offset U k
  pos := by
    have h := a.range.lo
    fin_cases k <;> simp [curve] <;> linarith
  upper := by
    have h := a.range.hi
    have l := a.range.lo
    have hm : 1 ≤ M := by exact_mod_cast (l.trans_le h).le
    fin_cases k <;> simp [curve] <;> linarith
  lower := by
    have h := a.range.hi
    have l := a.range.lo
    have hm : 1 ≤ M := by exact_mod_cast (l.trans_le h).le
    have g := a.range.gap
    fin_cases k <;> simp [curve] <;> linarith
  coeff := by
    fin_cases k
    · exact Short.one _
    · exact a.coeff.sub (Short.one _)
    exact a.coeff.mono (Nat.le_succ _)
  small := by
    have h := a.val.1
    have t := a.val.2
    have p : 0 ≤ radius L := inv_nonneg.mpr (Nat.cast_nonneg _)
    have s := abs_sub U.2 U.1
    fin_cases k <;> simp [Fits,offset] <;> constructor <;> linarith
  first := by
    fin_cases k
    · exact Short.zero _
    · exact a.terms.1.mono (Nat.le_succ _)
    exact a.terms.1.mono (Nat.le_succ _)
  second := by
    fin_cases k
    · exact a.terms.1.mono (Nat.le_succ _)
    · exact a.terms.2.sub a.terms.1
    exact a.terms.2.mono (Nat.le_succ _)

theorem shift_short (a : Request d L M) (dn : d ≤ n) (v : Light n V) :
    Light (n+2) (a.map V) := by
  have k := a.coeff.mono dn
  exact ⟨(a.first.mono (dn.trans (Nat.le_succ _))).sub (k.mul v.1),
    (a.second.mono (dn.trans (Nat.le_succ _))).sub (k.mul v.2)⟩

theorem tested_mem (hs : Short d s₀) (hu : Light d U) (k : Fin 3) :
    tested s₀ U.1 U.2 k ∈ opSet omegaK (d+5) := by
  have hw := W_mem hs
  have h : line s₀ U.1 U.2 ∈ opSet omegaK (d+3) :=
    opSet_add (opSet_mul (hu.1.mono (Nat.le_succ _)) hw) (hu.2.mono (Nat.le_add_right _ _))
  have l := opSet_mono _ (Nat.le_add_right (d+1) 2) hw
  fin_cases k
  · exact opSet_mono _ (Nat.le_succ _) (opSet_add l h)
  · exact opSet_mono _ (Nat.le_succ _) (opSet_div h (opSet_mono _ (Nat.le_succ _)
      (opSet_sub hw (opSet_one _ _))))
  exact opSet_add (opSet_one _ _) (opSet_div h l)

#print axioms tested_mem
end ConcreteF.Windows.Arch.Dom

