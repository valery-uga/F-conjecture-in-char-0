import MeshDepth

/-! Bound the cost of the two possible endpoint comparisons for every inactive candidate. -/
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

def Named (s : ℚ) (M : ℕ) (Z : Finset ℚ) (χ : R → Fin 4) :=
  ∃ z ∈ Z, χ (z:R) = 0 ∧ ∀ y, χ (endPt s M y z) = χ X

theorem end_observation (cfg : Start l D S M) (fit : M+6 ≤ n) (obs : Quiet T A 0 l n ε)
    (y : Bool) (hz : Short D z) (value : |z| ≤ D) :
    mass T.wt (fun i => A i ∧ T.colors i (endPt (radius S) M y z) ≠ T.colors i X) ≤ ε := by
  have ds := cfg.early
  have ls := cfg.hugeS
  have sm := cfg.order
  have sh : Short (M+1) (radius S) := (Short.nat sm).inv
  have sz := hz.mono (by omega : D ≤ M+1)
  have m := Nat.le_succ M
  have slopeBound : |slope M y z| ≤ radius l :=
    (cfg.small_slope y value).trans (by linarith only [radius_pos cfg.big])
  have a := obs 0 _ _ ((slope_short y sz m).mono (by omega : M+1+3 ≤ n))
    ((move_short y sz m sh).mono fit) slopeBound (cfg.small_move y value)
  simp_rw [last_end,show center 0 0 = X by simp [center,W]] at a
  exact a

theorem named_cost (cfg : Start l D S M) (fit : M+6 ≤ n) (obs : Quiet T A 0 l n ε)
    (z : ListBound Z D) (nn : 0 ≤ ε)
    (bad : mass T.wt (fun i => A i ∧ ¬∃ a ∈ Z, T.colors i (a:R) = 0) ≤ δ) :
    mass T.wt (fun i => A i ∧ ¬Named (radius S) M Z (T.colors i)) ≤ δ + (D:ℝ)*(2*ε) := by
  let F := fun (a : ↥Z) (i : T.Active) =>
    (A i ∧ T.colors i (endPt (radius S) M true a.val) ≠ T.colors i X) ∨
    (A i ∧ T.colors i (endPt (radius S) M false a.val) ≠ T.colors i X)
  have each (a : ↥Z) : mass T.wt (F a) ≤ 2*ε := by
    have h := fun y => end_observation cfg fit obs y (z.small _ a.2) (z.value _ a.2)
    exact (mass_or T.wt_nn (h true) (h false)).trans_eq (two_mul _).symm
  have all : mass T.wt (fun i => ∃ a, F a i) ≤ (D:ℝ)*(2*ε) := by
    refine (mass_exists_le _ T.wt_nn F).trans ((Finset.sum_le_sum (fun a _ => each a)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z.card) (by positivity)
  refine (mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn bad all)
  rintro i ⟨on,no⟩
  by_cases hit : ∃ a ∈ Z, T.colors i (a:R) = 0
  · obtain ⟨a,mem,e⟩ := hit
    refine Or.inr ⟨⟨a,mem⟩,?_⟩
    by_contra low
    apply no
    refine ⟨a,mem,e,?_⟩
    intro y
    cases y
    · exact Classical.byContradiction fun h => low (.inr ⟨on,h⟩)
    exact Classical.byContradiction fun h => low (.inl ⟨on,h⟩)
  exact .inl ⟨on,hit⟩

#print axioms named_cost
end ConcreteF.Windows.Arch.Mesh

