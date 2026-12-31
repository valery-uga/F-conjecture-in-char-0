import MeshRecord

/-! A changed indicator forces a disagreement in one fixed pole plane. -/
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

theorem active_mark (active : ActiveBall χ s₀ n L M)
    (range : Dom.Range M c₀) (short : Short n c₀) : χ (Dom.mark s₀ c₀) ≠ 0 := by
  have le : (0:ℚ) ≤ radius L := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h : Allowed n L M c₀ (0:Dom.Pair) :=
    ⟨range,short,⟨Short.zero _,Short.zero _⟩,by simp [Fits,le]⟩
  simpa only [Dom.perturb,add_zero,Dom.mark] using active _ _ h

theorem comparison (core : Core T) (i : T.Active) (pos : 0 < T.wt i)
    (ha : Dom.Range M c₀) (hb : Dom.Range M c₁)
    (hs : Short d s₀) (ca : Short d c₀) (cb : Short d c₁) (hz : Short d z)
    (room : d+12 ≤ actionDepth) (color : colors (T.colors i))
    (z0 : T.colors i (z:R) = 0)
    (active : T.colors i (Dom.mark s₀ c₀) ≠ 0) (low : T.colors i (Dom.mark s₀ c₀) ≠ T.colors i X)
    (high : T.colors i (Dom.mark s₀ c₁) = T.colors i X)
    (v : ∀ y, T.colors i (partnerAt s₀ c₀ c₁ y z) ≠ 0) :
    ∃ y, T.colors i (partnerAt s₀ c₀ c₁ y z) = T.colors i (bit y:R) := by
  obtain ⟨y,ne,ny,other⟩ := pick color (Dom.mark s₀ c₀)
  have m (c : ℚ) (h : Short d c) : Dom.mark s₀ c ∈ opSet omegaK actionDepth :=
    opSet_mono _ (by omega : d+2+4 ≤ actionDepth)
      (project_mem (hs.mono (Nat.le_add_right _ 2)) (h.mono (Nat.le_add_right _ 2)) (bp_short h))
  have my := bit_short y actionDepth
  have mp : partnerAt s₀ c₀ c₁ y z ∈ opSet omegaK actionDepth :=
    opSet_mono _ room (perturb_mem (hs.mono (Nat.le_add_right _ 5)) (cb.mono (Nat.le_add_right _ 5))
      (offset_short ca cb hz y))
  have line := line_rule (core.law.lines T.wt_nn i pos) my (m _ cb) mp
    ⟨0,by simp⟩ ⟨1,by simp⟩ (partner_line s₀ c₀ c₁ y z hb.lo)
  have q := core.law.quartets T.wt_nn i pos _ my _ (hz.mono (by omega : d ≤ actionDepth))
    _ (m _ ca) _ mp _ (neighbor_quartet _ _ _ _ _ ha.lo hb.lo) (by rwa [z0]) ne
    (by rw [z0]; exact active.symm)
  refine ⟨y,?_⟩
  rw [z0] at q
  rcases q with e|e|e
  · exact e
  · exact (v y e).elim
  rw [high,e] at line
  have three : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → c ≠ b →
      tricolor a b c := by decide +kernel
  exact (line (three _ _ _ ny (x_active color).1 active other ne low)).elim

#print axioms comparison
end ConcreteF.Windows.Arch.Mesh

