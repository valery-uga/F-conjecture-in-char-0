import MeshDisagreement

/-! Starting outside the desired color and ending inside gives a first crossing. -/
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

theorem crossing (P : ℕ → Prop) (lo : ¬P 0) (hi : P N) :
    ∃ i : Fin N, ¬P i.val ∧ P (i.val+1) := by
  induction N with
  | zero => exact (lo hi).elim
  | succ N ih =>
    by_cases h : P N
    · obtain ⟨i,a,b⟩ := ih h
      exact ⟨i.castSucc,a,b⟩
    exact ⟨Fin.last N,h,hi⟩

theorem Data.detect (cfg : Data s₀ M L N d Z) (core : Core T) (i : T.Active) (pos : 0 < T.wt i)
    (room : d+16 ≤ actionDepth) (le : d+9 ≤ n)
    (color : colors (T.colors i)) (h : fixed s₀ (T.colors i))
    (active : ActiveBall (T.colors i) s₀ n L M) (endcol : T.colors i (Dom.mark s₀ M) = T.colors i X)
    (hit : ∃ z ∈ Z, T.colors i (z:R) = 0) :
    ∃ j : Index N Z, (cfg.record j).occurs s₀ (T.colors i) := by
  have fst := start_color color h
  have last := cfg.path.end_eq
  obtain ⟨j,lo,hi⟩ := crossing (fun q => T.colors i (Dom.mark s₀ (node s₀ M N q)) = T.colors i X)
    (by simpa [node] using fst) (by rwa [last])
  obtain ⟨z,hz,zero⟩ := hit
  have r0 := cfg.in_range j false
  have d0 := cfg.depth j false
  have valid := active_mark active r0 (d0.mono (by omega))
  have other (y : Bool) : T.colors i
      (partnerAt s₀ (start s₀ M N j false) (start s₀ M N j true) y z) ≠ 0 := by
    let e : Index N Z := (j,false,y,⟨z,hz⟩)
    exact active _ _ ((cfg.record e).allowed le)
  obtain ⟨y,hy⟩ := comparison core i pos r0 (cfg.in_range j true)
    (cfg.short.mono (Nat.le_add_right _ 4)) d0 (cfg.depth j true)
    ((cfg.zs z hz).mono (Nat.le_add_right _ 4)) room color zero valid lo hi other
  exact ⟨(j,false,y,⟨z,hz⟩),hi,hy⟩

theorem detect (core : Core T) (i : T.Active) (pos : 0 < T.wt i)
    (cfg : Data (radius S) M L N d Z) (start : Start l D S M) (zs : ListBound Z D)
    (room : d+16 ≤ actionDepth) (le : d+9 ≤ n)
    (color : colors (T.colors i)) (h : fixed (radius S) (T.colors i))
    (named : Named (radius S) M Z (T.colors i))
    (active : ActiveBall (T.colors i) (radius S) n L M) :
    ∃ j : Index N Z, (cfg.record j).occurs (radius S) (T.colors i) := by
  have endRange := cfg.path.within (le_refl N)
  rw [cfg.path.end_eq] at endRange
  have sm := cfg.mn
  have last := active_mark active endRange (Short.nat (by omega))
  have h1 := endpoint core i pos start zs (by omega) color named last
  obtain ⟨z,hz,zero,_⟩ := named
  exact cfg.detect core i pos room le color h active h1 ⟨z,hz,zero⟩

#print axioms detect
end ConcreteF.Windows.Arch.Mesh

