import ResidualMatched
import CRTLatticeBatch

/-!
# A schedule stated solely in terms of the requested field lists

The next tolerance is fixed before any scalar of the new round has
been chosen. The finite-place conditions include the possible prime
support of every earlier reply in the current round. The union of all
places and the common lattice can be fixed after the final round.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve MeasureTheory
open RationalSections.Localization (placeNorm AllPlaces)
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.TriEnergy.Residual.Reservation (Bounded)
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4900
set_option maxHeartbeats 1900000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {I J X : Type} [Fintype I] [LinearOrder I] [Fintype X]
    {o : Offer Groundˣ J} {t : ℝ} {A C e d : ℕ} {pairs : Finset (Ground × Ground)}

def cube (P : Finset Place) : Arc P where
  c _ := 1
  d _ := 1
  R _ := 1
  S _ := 1
  hR _ := one_pos
  hS _ := one_pos

theorem cube_size (P : Finset Place) (h : primeP ≤ A) : Bounded (cube P) A := by
  have one : (1:ℝ) ≤ A := by linarith only [budget_real h]
  constructor <;> intro v <;> simpa [cube] using one

theorem cube_ring (v : ↥P) : (cube P).RingAt v := ⟨norm_one.le,rfl⟩

structure Coefficients (pairs : Finset (Ground × Ground)) (A : ℕ) where
  d : ℕ
  big : primeP ≤ d
  size : scalarBound d ≤ A
  mem : ∀ b ∈ pairs, RatFunc.C b.1 ∈ opSet omegaK d ∧ RatFunc.C b.2 ∈ opSet omegaK d

structure Seed (P : Finset Place) (X : Type) [Fintype X] (A : ℕ) where
  base : X → Arc P
  w : X → ℝ
  valid : IsLaw w
  size : ∀ l, Bounded (base l) A
  outside : ∀ l v, v ∉ priorSet P A → (base l).RingAt v

def cubeSeed (P : Finset Place) (h : primeP ≤ A) : Seed P Unit A :=
  ⟨fun _ => cube P,fun _ => 1,⟨fun _ => one_pos.le,by simp⟩,
    fun _ => cube_size P h,fun _ v _ => cube_ring v⟩

structure Schedule (I : Type) [Fintype I] [LinearOrder I]
    (o : Offer Groundˣ J) (t : ℝ) (A C : ℕ) where
  rounds : ℕ
  enough : 1 < (rounds:ℝ)*t
  count : 2 ≤ (Fintype.card I:ℝ)*t
  big : primeP ≤ A
  inc : A ≤ C
  pos : 0 < t
  small : t ≤ 1
  tol : t⁻¹ ≤ A
  span : rounds ≤ C
  slots : Fintype.card I ≤ C
  call : Fin rounds → I → J
  before : Fin rounds → ℕ
  after : Fin rounds → ℕ
  start : ∀ r, A ≤ before r
  grow : ∀ r, before r ≤ after r
  stop : ∀ r, after r ≤ C
  next : ∀ r s : Fin rounds, s.val = r.val+1 → E (E (after r)) ≤ before s
  depth : Fin rounds → I → ℕ
  wide : ∀ r i, primeP ≤ depth r i
  bound : ∀ r i, scalarBound (depth r i) ≤ after r
  short : ∀ r i (a : ↥(o.lists (call r i))), RatFunc.C a.val.val ∈ opSet omegaK (depth r i)
  length : ∀ r i, (o.lists (call r i)).card ≤ after r
  arch : ∀ r i (a : ↥(o.lists (call r i))) v,
    placeNorm (.inl v) (a.val.val-1) ≤ ((before r:ℝ)^6)⁻¹
  fin : ∀ r i (a : ↥(o.lists (call r i))) (v : Place),
    (Ideal.absNorm v.asIdeal ≤ before r ∨
      ∃ j < i, Ideal.absNorm v.asIdeal ≤ scalarBound (depth r j)) →
    placeNorm (.inr v) (a.val.val-1) ≤ ((before r:ℝ)^6)⁻¹

namespace Schedule
variable (s : Schedule I o t A C)

theorem pre (r : Fin s.rounds) : primeP ≤ s.before r := s.big.trans (s.start r)
theorem post (r : Fin s.rounds) : primeP ≤ E (s.after r) :=
  (s.pre r).trans ((s.grow r).trans (E.grows _))

def priorBox : ℕ → Arc (below C)
  | 0 => cube _
  | k+1 => if h : k < s.rounds then
      nextBox _ (s.post ⟨k,h⟩) (priorSet _ (s.after ⟨k,h⟩)) else cube _

theorem prior_size (r : Fin s.rounds) : Bounded (s.priorBox r.val) (s.before r) := by
  rcases r with ⟨_ | k,hk⟩
  · exact cube_size _ (s.pre _)
  have h : k < s.rounds := by omega
  rw [priorBox,dif_pos h]
  exact (next_bounded _ _).mono (Nat.cast_le.mpr (s.next ⟨k,h⟩ ⟨k+1,hk⟩ rfl))

theorem prior_off (r : Fin s.rounds) (v : ↥(below C)) (hv : v ∉ priorSet _ (s.before r)) :
    (s.priorBox r.val).RingAt v := by
  rcases r with ⟨_ | k,hk⟩
  · exact cube_ring _
  have h : k < s.rounds := by omega
  rw [priorBox,dif_pos h]
  refine next_off _ _ _ fun le => hv ?_
  exact (show Ideal.absNorm v.val.asIdeal ≤ s.after ⟨k,h⟩ from le).trans
    ((E.grows _).trans ((E.grows _).trans (s.next ⟨k,h⟩ ⟨k+1,hk⟩ rfl)))

def stage (co : Coefficients pairs A) (w : Seed (below C) X A) (r : Fin s.rounds) :
    BatchData (below C) (fun i => o.lists (s.call r i)) pairs X t (s.before r) (s.after r) where
  big := s.pre r
  growth := s.grow r
  pt := s.pos
  tol := s.tol.trans (Nat.cast_le.mpr (s.start r))
  dom _ le := below_extends (le.trans (s.stop r))
  old := s.priorBox r.val
  oldSize := s.prior_size r
  oldOff := s.prior_off r
  base := w.base
  w := w.w
  valid := w.valid
  size l := (w.size l).mono (Nat.cast_le.mpr (s.start r))
  outside l v h := w.outside l v (fun le => h (le.trans (s.start r)))
  d := co.d
  dBig := co.big
  dBound := co.size.trans (s.start r)
  coeff := co.mem
  depth := s.depth r
  wide := s.wide r
  bound := s.bound r
  short := s.short r
  count := s.length r
  arch := s.arch r
  fin := s.fin r

include s in
theorem final_cap (v : Place) (hv : v ∈ below C) : Ideal.absNorm v.asIdeal ≤ E C := by
  have high := s.big.trans s.inc
  have lo := primeP_prime.two_le.trans high
  exact (below_bound C v hv).trans
    (((Within.start lo (Nat.le_refl C)).pow (dimWithin high)).pay lo)

def program (co : Coefficients pairs A) (w : Seed (below C) X A) :
    Program (below C) I X o pairs t (E C) where
  rounds := s.rounds
  enough := s.enough
  count := s.count
  big := s.big.trans (s.inc.trans (E.grows C))
  pos := s.pos
  small := s.small
  tol := s.tol.trans (Nat.cast_le.mpr (s.inc.trans (E.grows _)))
  sat := below_saturated _
  cap := s.final_cap
  span := s.span.trans (E.grows _)
  slots := s.slots.trans (E.grows _)
  call := s.call
  before := s.before
  after := s.after
  pay r := E.mono (s.stop r)
  data r := (s.stage co w r).build
  ref := s.priorBox
  source _ := rfl
  target r := by
    rw [priorBox,dif_pos r.isLt]
    rfl

variable [Nonempty I]
include s in
theorem rows {Y : Type} [Fintype Y] (co : Coefficients pairs A)
    (depth : supportDepth (E C) ≤ e)
    (T : Table Ground) (w : Y → ℝ) (hw : ∀ i, 0 ≤ w i)
    (m c l u : Y → Ground) (hp : ∀ i, (l i,u i) ∈ pairs)
    {d : ℝ} (hd : (pairs.card:ℝ) ≤ d) :
    RowArithmetic T w m c l u o omegaK e t d :=
  (s.program co (cubeSeed _ s.big)).rows depth T w hw m c l u hp hd

#print axioms program
#print axioms rows
end Schedule
end ConcreteF.TriEnergy.Residual.FixedField
