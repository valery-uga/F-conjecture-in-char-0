import GridMass

/-! Coordinates in the moving pole plane and elementary operation-depth bounds. -/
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

def project (s c : ℚ) (U : Pair) : R := U.1 + (U.2:R)/(W s - c)
def basePt (c : ℚ) : Pair := (1-c,c*(1-c))
def mark (s c : ℚ) := project s c (basePt c)
def perturb (s c : ℚ) (U : Pair) := project s c (basePt c + U)

theorem w_sub (s c : ℚ) : W s - (c:R) ≠ 0 := by
  have h := PolePair.X_nonzero ((c-s:ℚ):Ground)
  rw [map_ratCast,Rat.cast_sub] at h
  exact ne_of_eq_of_ne (by unfold W; ring) h

theorem w_ne (s : ℚ) : W s ≠ 0 := by simpa using w_sub s 0
theorem w_one (s : ℚ) : W s - 1 ≠ 0 := by simpa using w_sub s 1

theorem project_add (s c : ℚ) (U V : Pair) :
    project s c (U+V) = project s c U + project s c V := by
  simp only [project,Prod.fst_add,Prod.snd_add,Rat.cast_add]; ring

theorem project_sub (s c : ℚ) (U V : Pair) :
    project s c (U-V) = project s c U - project s c V := by
  simp only [project,Prod.fst_sub,Prod.snd_sub,Rat.cast_sub]; ring

theorem project_smul (s c a : ℚ) (U : Pair) :
    project s c (a • U) = (a:R)*project s c U := by
  simp only [project,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Rat.cast_mul]; ring

theorem mark_eq (s c : ℚ) : mark s c = (1-(c:R))*W s/(W s-c) := by
  have h := w_sub s c
  simp only [mark,project,basePt,Rat.cast_sub,Rat.cast_one,Rat.cast_mul]
  field_simp
  ring

theorem proj_eq (s c : ℚ) (U : Pair) :
    perturb s c U = (1-(c:R))*W s/(W s-c) + (U.1+(U.2:R)/(W s-c)) := by
  rw [perturb,project_add,←mark_eq]; rfl

theorem W_mem (hs : Short d s₀) : W s₀ ∈ opSet omegaK (d+1) := opSet_add (opSet_X _ _) hs

theorem project_mem (hs : Short d s₀) (hc : Short d c₀) (hu : Light d U) :
    project s₀ c₀ U ∈ opSet omegaK (d+4) := by
  have v := opSet_sub (W_mem hs) (hc.mono (Nat.le_succ _))
  exact opSet_add (hu.1.mono (Nat.le_add_right _ 3))
    (opSet_div (hu.2.mono (Nat.le_add_right _ 2)) v)

theorem bp_short (hc : Short d c₀) : Light (d+2) (basePt c₀) := by
  have l := (Short.one d).sub hc
  exact ⟨l.mono (Nat.le_succ _),(hc.mono (Nat.le_succ _)).mul l⟩

theorem Light.mono (h : Light d U) (a : d ≤ n) : Light n U := ⟨h.1.mono a,h.2.mono a⟩
theorem Light.add (u : Light d U) (v : Light d V) : Light (d+1) (U+V) := ⟨u.1.add v.1,u.2.add v.2⟩
theorem Light.sub (u : Light d U) (v : Light d V) : Light (d+1) (U-V) := ⟨u.1.sub v.1,u.2.sub v.2⟩
theorem Light.smul (ha : Short d a) (u : Light d U) : Light (d+1) (a • U) :=
  ⟨ha.mul u.1,ha.mul u.2⟩

theorem perturb_mem (hs : Short d s₀) (hc : Short d c₀) (hu : Light d U) :
    perturb s₀ c₀ U ∈ opSet omegaK (d+7) :=
  project_mem (hs.mono (Nat.le_add_right _ 3)) (hc.mono (Nat.le_add_right _ 3))
    ((bp_short hc).add (hu.mono (Nat.le_add_right _ 2)))

#print axioms perturb_mem
end ConcreteF.Windows.Arch.Dom

