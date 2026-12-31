import WalkData

/-! Combining active points, returns and the three line tests excludes a disagreement. -/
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
namespace ConcreteF.Windows.Arch.Walk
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
open Mesh
open RationalSections.LabelHeight (runs lin sub_const)
open ConcreteF.SecondChart (sec timesX)
variable {c₀ c₁ : ℚ} {U V : Dom.Pair}
open JointWindow (Across)
variable {J : ℕ}

theorem impossible (cfg : Sizes M L d J w) (r : Record M L d) (hs : Short d s₀)
    (le : cap w ≤ n) (room : n+10 ≤ actionDepth) (law : LinesOn (opSet omegaK actionDepth) χ)
    (col : colors χ) (occ : r.occurs s₀ χ)
    (all : ActiveBall χ s₀ n L M) (ret : twoReturns s₀ r J w χ) : False := by
  obtain ⟨⟨j,hj,jm,eqA,_⟩,⟨i,hi,im,eqX,eqY⟩⟩ := ret
  obtain ⟨N,hn,nw,eq⟩ := synchronized cfg.big cfg.jw hi im hj jm
  rw [ahead_eq] at eqA
  rw [away_eq] at eqX eqY
  have a := cfg.scale_short le jm (ahead_short cfg.big cfg.jw)
  have b := cfg.scale_short le im (away_short w)
  obtain ⟨mx,my,ma⟩ := cfg.main_points r hs le
  have low := ((Nat.le_add_right _ 3).trans cfg.dw).trans (((jump 40).grows _).trans le)
  have test (U : Dom.Pair) (h : Allowed n L M r.pole U) :
      Dom.perturb s₀ r.pole U ∈ opSet omegaK actionDepth ∧ χ (Dom.perturb s₀ r.pole U) ≠ 0 :=
    ⟨opSet_mono _ (by omega : n+7 ≤ actionDepth) (perturb_mem (hs.mono low) h.coeff h.terms),
      all _ _ h⟩
  refine segment law (origin s₀ r) (finish s₀ r) (apex s₀ r) ((i:ℚ)*away w)
    ((j:ℚ)*ahead J w) hn eq (anchor_colors r col occ)
    (opSet_mono _ (by omega) ma) ⟨return_mem ma my mx a room,eqA⟩
    ⟨return_mem mx ma mx b room,eqX⟩ ⟨return_mem my ma mx b room,eqY⟩ ?_ ?_
  · intro k hk
    have h := test _ (cfg.inside r hn nw hk im le).1
    rw [along_eq] at h
    exact h
  intro k hk
  have h := test _ (cfg.inside r hn nw hk.le im le).2
  rw [across_eq] at h
  exact h

theorem joint_bound (core : Core T) (big : primeP ≤ u) (late : count u ≤ r)
    (cfg : Sizes M L d (count u) w) (v : Record M L d) (hs : Short d s₀)
    (le : cap w ≤ n) (room : n+10 ≤ actionDepth)
    (a : Joint T A s₀ v.pole u r w ν)
    (col : ∀ i, A i → colors (T.colors i))
    (occ : ∀ i, A i → v.occurs s₀ (T.colors i))
    (all : ∀ i, A i → ActiveBall (T.colors i) s₀ n L M) :
    mass T.wt A ≤ 36*loss u := by
  obtain ⟨one,two⟩ := cfg.both v
  have first := a.repeat big late one (apex s₀ v) (apex s₀ v)
  have second := a.repeat big late two (origin s₀ v) (finish s₀ v)
  refine (Pencil.mass_pos T.wt_nn ?_).trans
    ((mass_or T.wt_nn a.miss (mass_or T.wt_nn first second)).trans_eq (by ring))
  intro i pos on
  rcases lt_or_ge (atCore T a.f i) (poleLevel u) with no|high
  · exact .inl ⟨on,no⟩
  by_contra bad
  exact impossible cfg v hs le room (core.law.lines T.wt_nn i pos) (col i on) (occ i on) (all i on)
    ⟨Classical.byContradiction fun h => bad (.inr (.inl ⟨high,h⟩)),
     Classical.byContradiction fun h => bad (.inr (.inr ⟨high,h⟩))⟩

#print axioms joint_bound
end ConcreteF.Windows.Arch.Walk

