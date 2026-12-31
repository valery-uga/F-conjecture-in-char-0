import MeshNamed

/-! The two endpoint indicators are different on the covered event. -/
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

def colors (χ : R → Fin 4) := tricolor (χ 0) (χ 1) (χ X)

theorem pick (hc : colors χ) (r : R) :
    ∃ y : Bool, χ (bit y:R) ≠ χ r ∧ χ (bit y:R) ≠ 0 ∧ χ (bit y:R) ≠ χ X := by
  have e : ∀ a b c d : Fin 4, tricolor a b c →
      (a ≠ d ∧ a ≠ 0 ∧ a ≠ c) ∨ (b ≠ d ∧ b ≠ 0 ∧ b ≠ c) := by decide +kernel
  rcases e _ _ _ (χ r) hc with l|r
  · exact ⟨false,by simpa [bit] using l⟩
  exact ⟨true,by simpa [bit] using r⟩

theorem x_active (hc : colors χ) : χ X ≠ 0 ∧ χ 0 ≠ χ X ∧ χ 1 ≠ χ X := by
  have e : ∀ a b c : Fin 4, tricolor a b c → c ≠ 0 ∧ a ≠ c ∧ b ≠ c := by decide +kernel
  exact e _ _ _ hc

theorem endpoint (core : Core T) (i : T.Active) (pos : 0 < T.wt i)
    (cfg : Start l D S M) (z : ListBound Z D) (room : M+7 ≤ actionDepth)
    (hc : colors (T.colors i)) (h : Named (radius S) M Z (T.colors i))
    (active : T.colors i (Dom.mark (radius S) M) ≠ 0) :
    T.colors i (Dom.mark (radius S) M) = T.colors i X := by
  obtain ⟨a,ha,zero,all⟩ := h
  obtain ⟨y,ne,ny,other⟩ := pick hc (Dom.mark (radius S) M)
  have ds := cfg.early
  have ls := cfg.hugeS
  have sm := cfg.order
  have sz := (z.small _ ha).mono (by omega : D ≤ M+1)
  have sh : Short (M+1) (radius S) := (Short.nat sm).inv
  have hu : Short (M+1) M := Short.nat (Nat.le_succ _)
  have mem : Dom.mark (radius S) M ∈ opSet omegaK actionDepth := opSet_mono _ room
    (project_mem (sh.mono (Nat.le_add_right _ 2)) (hu.mono (Nat.le_add_right _ 2)) (bp_short hu))
  have p := core.law.quartets T.wt_nn i pos _ (bit_short y _) _
    (sz.mono (by omega : M+1 ≤ actionDepth)) _ mem _
    (opSet_mono _ room (end_short y sz (Nat.le_succ _) sh)) _ (end_quartet _ cfg.ms _ _)
    (by rwa [zero]) ne (by rw [zero]; exact active.symm)
  rw [all,zero] at p
  rcases p with l|m|r
  · exact (other l.symm).elim
  · exact ((x_active hc).1 m).elim
  exact r.symm

theorem start_color (hc : colors χ) (h : fixed s₀ χ) :
    χ (Dom.mark s₀ (1+s₀)) ≠ χ X := h.2.2.2 ▸ (x_active hc).2.1

#print axioms endpoint
end ConcreteF.Windows.Arch.Mesh

