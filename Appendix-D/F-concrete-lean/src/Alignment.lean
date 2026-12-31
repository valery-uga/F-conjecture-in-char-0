import StarsCert
import VecClipConsistentPlaces
import WindowsProof

/-!
# Agreement of the two readings of a place

These estimates use the actual finite row exclusion and quantitative
weak approximation on the chosen cyclotomic field. The input is two
families of nearly invariant functions. Their indices can range over
any finite family of places, including the archimedean places.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open RationalSections.LabelHeight RationalSections.Localization
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows
set_option maxRecDepth 4096
set_option maxHeartbeats 280000

variable {V : Type*} {T : Table Ground}
variable {B : Finset (RatFunc Ground)} {h : RatFunc Ground}

abbrev tol := allowance

def budgetMass (τ : ℝ) := ((tol/4/4)*(separationLevel τ (tol/4))^2)

theorem tol_le : tol ≤ 1 := by norm_num [tol,allowance]

/-- The amount at which the finite row exclusion must be applied is
strictly positive. It does not depend on the number of places. -/
theorem budgetMass_ok {τ : ℝ} (ht : 0 < τ) (ht1 : τ ≤ 1) :
    budgetMass τ ∈ Set.Ioc 0 1 := by
  have u : 0 < tol := allowance_pos
  have a : 0 < tol/4 := by positivity
  have b : tol/4 ≤ 1 := by linarith [tol_le]
  obtain ⟨l,_⟩ := separationL_bounds ht ht1 a b
  have g : 0 < separationL τ (tol/4) := zero_lt_one.trans_le l
  have p : 0 < separationLevel τ (tol/4) := by unfold separationLevel; positivity
  have r : separationLevel τ (tol/4) ≤ 1 :=
    (div_le_one (by positivity : 0 < 2*separationL τ (tol/4))).mpr (by linarith)
  unfold budgetMass
  exact ⟨by positivity, mul_le_one₀ (by linarith) (sq_nonneg _) (pow_le_one₀ p.le r)⟩

/-- Comparing a transported family (left) and a family on the current
certificate (right). At most two units of loss are charged to a failed
refresh, and at most three to the other coverage. The sixth is for
choosing unequal indices. -/
structure Alignment (T : Table Ground) (B : Finset (RatFunc Ground))
    (h : RatFunc Ground) (left right : V → T.Active → Prop) where
  τ : ℝ
  pos : 0 < τ
  top : τ ≤ 1
  x : ℕ
  y : ℕ
  b : ℕ
  small : B ⊆ opSet omegaK x
  linear : ∀ z ∈ B, isSection z
  direction : h ∈ opSet omegaK x
  line : isSection h
  nz : h ≠ 0
  first : primeP ≤ x
  enough : (budgetMass τ)⁻¹ ≤ (x:ℝ)
  room : Row.maxCost x ≤ actionDepth
  budget : Row.maxCost x ≤ y
  size : Tree.levels (separationError τ (tol/4) (Row.precisionAt x) / 2) ≤ y
  width : 0 < b ∧ b ≤ y
  places : Finset (AllPlaces Ground)
  coarse : ∀ v : PrimeOf Ground, Sum.inr v ∈ places → Ideal.absNorm v.asIdeal ≤ P y
  idPlace : V → ↥places
  f : ↥places → T.Point → ℝ
  g : ↥places → T.Point → ℝ
  familyL : Family T f (singles (Row.motion h) places (E (E y)) b)
    (separationError τ (tol/4) (Row.precisionAt x))
  familyR : Family T g (singles (Row.motion h) places (E (E y)) b)
    (separationError τ (tol/4) (Row.precisionAt x))
  coverL : mass T.wt (fun p => Cert B (T.colors p) ∧
    ∃ v, left v p ∧ f (idPlace v) (row T T.core p) < τ) ≤ 2*tol
  coverR : mass T.wt (fun p => Cert B (T.colors p) ∧
    ¬ ∃ j, τ ≤ g j (row T T.core p) ∧ ∀ v, idPlace v = j → right v p) ≤ 3*tol

variable {left right : V → T.Active → Prop}

namespace Alignment
variable (a : Alignment T B h left right)

theorem lo : 100 ≤ a.x :=
  (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans a.first)

theorem limit : a.x ≤ Row.wide a.x :=
  (Nat.le_add_right _ _).trans (Row.wide_bound a.lo)

theorem p : 0 < Row.precisionAt a.x := Row.rate_pos (a.lo.trans a.limit)

theorem d : Row.cap (Row.wide a.x) ≤ Row.maxCost a.x :=
  (P.grows (Row.cap (Row.wide a.x))).trans (Row.need_wide a.lo)

theorem l : primeP ≤ Row.cap (Row.wide a.x) :=
  a.first.trans (a.limit.trans ((Row.seed_lower _).trans (Row.seed_le_cap _)))

theorem shift0 (z : RatFunc Ground) : Row.motion z 0 = 1 := by
  ext r
  simp [Row.motion, Motions.translation_apply]

theorem ex (core : Core T) :
    TranslationExclusion T (fun i => Cert B (T.colors i)) (Row.tests omegaK a.x h)
      (budgetMass a.τ) (Row.precisionAt a.x) :=
  Row.regular_linear T (budgetMass_ok a.pos a.top) a.lo a.enough
    a.nz a.line a.direction a.small a.linear core.tests core.expand a.room
    (fun i => Cert B (T.colors i)) (fun _ g => g)

theorem ex_plain (core : Core T) :
    TranslationExclusion T (fun i => Cert B (T.colors i))
      ((Row.scalars omegaK (Row.cap (Row.wide a.x))).image (Row.motion h))
      ((tol/4/4)*(separationLevel a.τ (tol/4))^2) (Row.precisionAt a.x) := a.ex core

theorem onList {t : ℕ} {η : ℝ} (L : primeP ≤ t) (U : t ≤ a.y) (hp : 0 < η)
    (size : Tree.levels (separationError a.τ (tol/4) η / 2) ≤ a.y)
    (exclusion : TranslationExclusion T (fun i => Cert B (T.colors i))
      ((Row.scalars omegaK t).image (Row.motion h))
      ((tol/4/4)*(separationLevel a.τ (tol/4))^2) η)
    (L1 : Family T a.f (singles (Row.motion h) a.places (E (E a.y)) a.b)
      (separationError a.τ (tol/4) η))
    (L2 : Family T a.g (singles (Row.motion h) a.places (E (E a.y)) a.b)
      (separationError a.τ (tol/4) η)) :
    mass T.wt (conflict T (fun i => Cert B (T.colors i)) a.f a.g a.τ) ≤ tol :=
  consistent_ground (Row.motion h) a.places (shift0 h) (Row.motion_add h)
    L U a.width.1 a.width.2 a.coarse
    (Z := Row.scalars omegaK t) (fun _ hz => Row.scalar_iff.mp hz)
    a.pos a.top allowance_pos tol_le hp size T (fun i => Cert B (T.colors i))
    exclusion L1 L2

theorem consistent (core : Core T) :
    mass T.wt (conflict T (fun i => Cert B (T.colors i)) a.f a.g a.τ) ≤ tol :=
  a.onList (t := Row.cap (Row.wide a.x)) (η := Row.precisionAt a.x)
    a.l (a.d.trans a.budget) a.p a.size (a.ex_plain core) a.familyL a.familyR

include a in
theorem estimate (core : Core T) :
    mass T.wt (fun p => Cert B (T.colors p) ∧ ∃ v, left v p ∧ ¬right v p) ≤ 6*allowance := by
  have bound := mass_or T.wt_nn a.coverL (mass_or T.wt_nn a.coverR (a.consistent core))
  refine le_trans (mass_mono T.wt_nn ?_) (bound.trans_eq (by unfold tol; ring))
  rintro p ⟨cert,v,l,r⟩
  rcases lt_or_ge (a.f (a.idPlace v) (row T T.core p)) a.τ with small|big
  · exact Or.inl ⟨cert,v,l,small⟩
  refine Or.inr ?_
  by_cases tag : ∃ j, a.τ ≤ a.g j (row T T.core p) ∧
      ∀ v, a.idPlace v = j → right v p
  · obtain ⟨j,hj,ok⟩ := tag
    exact Or.inr ⟨cert,a.idPlace v,j,fun eq => r (ok v eq),big,hj⟩
  exact Or.inl ⟨cert,tag⟩
end Alignment

#print axioms Alignment.consistent
#print axioms Alignment.estimate
end ConcreteF.Windows
