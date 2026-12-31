import GridRequest

/-! Simultaneous activity of every later perturbation in every permitted pole plane. -/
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

def ActiveBall (χ : R → Fin 4) (s : ℚ) (d L M : ℕ) :=
  ∀ c U, Allowed d L M c U → χ (perturb s c U) ≠ 0

theorem any_failure (core : Core T) (hs : Short d s₀)
    (room : gridCap (d+1)+7 ≤ actionDepth) {i : T.Active} (hi : 0 < T.wt i)
    (on : A i) (colors : tricolor (T.colors i 0) (T.colors i 1) (T.colors i (W s₀)))
    (a : Allowed d L M c₀ U) (bad : T.colors i (perturb s₀ c₀ U) = 0)
    (hv : Light (gridCap (d+1)) V) :
    ∃ k, wrong T A s₀ i k ((a.request k).map V) = 1 := by
  have low : d+1 ≤ gridCap (d+1) := (jump 10).grows _
  have up := (Nat.le_succ _).trans low
  have mem (k) : readAt s₀ c₀ U V k ∈ opSet omegaK actionDepth :=
    opSet_mono _ room (tested_mem (hs.mono (up.trans (Nat.le_add_right _ 2)))
      (shift_short (a.request k) low hv) k)
  have mp := opSet_mono _ ((Nat.add_le_add_right up 7).trans room) (perturb_mem hs a.coeff a.terms)
  by_contra! none
  have eq (k) : T.colors i (readAt s₀ c₀ U V k) = T.colors i (center s₀ k) := by
    by_contra ne
    exact none k (flag_true ⟨on,ne⟩)
  have h : ∀ a b c : Fin 4, tricolor a b c →
      b ≠ a ∧ b ≠ c ∧ a ≠ c ∧ ¬((0:Fin 4) = b ∨ 0 = a ∨ 0 = c) := by decide +kernel
  have r := h _ _ _ colors
  have q := core.law.quartets T.wt_nn i hi _ (mem 2) _ (mem 1) _ (mem 0) _ mp _
    (activity_quartet s₀ c₀ U V a.range.lo)
  rw [eq,eq 1,eq 0,bad] at q
  exact r.2.2.2 (q r.1 r.2.1 r.2.2.1)

theorem activity (core : Core T) (big : primeP ≤ d)
    (hl : 0 < L) (ld : L ≤ d) (md : M ≤ d) (hs : Short d s₀)
    (sz : ((M:ℚ)+4)*radius L ≤ radius x) (fit : gridCap (d+1) ≤ n)
    (room : gridCap (d+1)+7 ≤ actionDepth)
    (quiet : Quiet T A s₀ x n ε)
    (colors : ∀ i, A i → tricolor (T.colors i 0) (T.colors i 1) (T.colors i (W s₀))) :
    mass T.wt (fun i => A i ∧ ¬ActiveBall (T.colors i) s₀ d L M) ≤ 6*factor M*ε := by
  refine union_mass (big.trans (Nat.le_succ _)) hl (ld.trans (Nat.le_succ _)) (md.trans (Nat.le_succ _))
    sz fit quiet ?_
  rintro i hi ⟨on,fail⟩
  unfold ActiveBall at fail
  push Not at fail
  obtain ⟨c,u,ok,bad⟩ := fail
  exact ⟨ok.request,fun _ hv _ => any_failure core hs room hi on (colors i on) ok bad hv⟩

#print axioms activity
end ConcreteF.Windows.Arch.Dom

