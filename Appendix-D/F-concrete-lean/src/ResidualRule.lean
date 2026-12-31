import ResidualWindow
import CRTLatticeTreeCost
import CRTLatticeBranch

/-!
# A recursive arithmetic tree for row coverage

Upon seeing the center, a caller can ask for all the tests of depth
K b in the specified window, where b bounds both the center and the
window. The node depth also pays for a simultaneous scalar experiment
on any number of rows using the fixed coefficient pairs.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve MeasureTheory
open RationalSections.Localization (placeNorm AllPlaces)
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4500
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {t : ℝ} {K : Size} {A x d e : ℕ} {pairs : Finset (Ground × Ground)}

theorem extra_allowed (x d : ℕ) : Extra x d (extra x d) where
  short a := (mem_extra.mp a.property).1
  arch a v := (mem_extra.mp a.property).2 _ (sites_arch x v)
  fin a v hv := (mem_extra.mp a.property).2 _ ((sites_fin x v).mpr hv)

theorem succ_room (big : primeP ≤ x) : x+1 ≤ E x := by
  have lo := primeP_prime.two_le.trans big
  exact ((Within.start lo (Nat.le_refl _)).add
    (Within.start lo (primeP_prime.pos.trans_le big))).pay (primeP_prime.pos.trans_le big)

theorem node_paid (K : Size) (h : ℕ) (big : primeP ≤ x) :
    let b := treeCost K h (E x)
    H 0 (treeCost K h) b + 1 ≤ treeCost K (h+1) x := by
  intro b
  have up := big.trans ((E.grows _).trans ((treeCost K h).grows _))
  exact (succ_room (up.trans ((H 0 (treeCost K h)).grows b))).trans
    (treeCost_room K h big (primeP_prime.pos.trans_le big))

def Front (K : Size) (e x : ℕ) (o : Branch t) :=
  ∃ b, E x ≤ b ∧ b ≤ e ∧ Legal (E x) b o.center ∧ extra x (K b) ⊆ o.tests

theorem Front.center {o : Branch t} (h : Front K e x o) :
    ∀ a ∈ o.center, RatFunc.C (a:Ground) ∈ opSet omegaK e := by
  obtain ⟨_,_,le,small,_⟩ := h
  exact fun a ha => opSet_mono _ le (small.short ⟨a,ha⟩)

structure RowReady (K : Size) (pairs : Finset (Ground × Ground)) (e x : ℕ)
    (o : Branch t) : Prop where
  front : Front K e x o
  rows : ∀ {Y : Type} [Fintype Y] (T : Table Ground) (w : Y → ℝ),
    (∀ i, 0 ≤ w i) → ∀ m c l u : Y → Ground, (∀ i, (l i,u i) ∈ pairs) →
    ∀ {d : ℝ}, (pairs.card:ℝ) ≤ d → RowArithmetic T w m c l u o omegaK e t d

theorem row_rule (K : Size) (co : Coefficients pairs A)
    (big : primeP ≤ A) (pos : 0 < t) (small : t ≤ 1) (tol : t⁻¹ ≤ A)
    (lim : H 1 K A ≤ e) :
    Rule t (levels t) A (treeCost K) (RowReady K pairs e) := by
  refine ⟨big,tol,fun h _ _ ax => treeCost_center K h (big.trans ax),?_⟩
  intro h _ x ax step T center
  let b := treeCost K h (E x)
  have xb : E x ≤ b := (treeCost K h).grows _
  have ab : A ≤ b := ax.trans ((E.grows _).trans xb)
  have ample := node_paid K h (big.trans ax)
  have paid : H 0 (treeCost K h) b ≤ treeCost K (h+1) x := (Nat.le_succ _).trans ample
  have out := step.trans ((treeCost_paid K big tol pos).trans lim)
  have be := (treeCost_center K h (big.trans ax)).trans out
  refine ⟨b,xb,paid,?_⟩
  intro reply req
  have next : K b ≤ H 0 (treeCost K h) b :=
    (treeCost_le K h b).trans ((treeCost K h).mono (E.grows b) |>.trans (tick_first _ _))
  have other : K b ≤ treeCost K (h+1) x - 1 := next.trans (Nat.le_sub_one_of_lt ample)
  refine ⟨extra x (K b),(extra_allowed _ _).mono le_rfl other le_rfl,
    ⟨⟨b,xb,be,center,branch_extra _ _ _⟩,?_⟩⟩
  intro Y _ table w hw m c l u hp d hd
  have bbig := big.trans ab
  have bt := tol.trans (Nat.cast_le.mpr ab)
  let schedule := branchSchedule (treeCost K h) bbig pos small bt
    T reply req (extra x (K b))
  let _ := slot_nonempty pos
  have depth := (standard_price (treeCost K h) bbig bt).trans (paid.trans out)
  let coeff : Coefficients pairs b := ⟨co.d,co.big,co.size.trans ab,co.mem⟩
  exact schedule.rows coeff depth table w hw m c l u hp hd

#print axioms row_rule
end ConcreteF.TriEnergy.Residual.FixedField
