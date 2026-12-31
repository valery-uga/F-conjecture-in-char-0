import FRMomEnergyRow

/-!
# Finite trees of common scalar tests

A support is a finite set of multipliers containing 1. An internal
node has the first child (the offered support), a finite family of other
child supports (the lists in the arithmetic lemma), and tests including
all of these supports. Its return contains every test times every member
of the offered support. The height and all returns are independent of
the eventual choice of the averaging weights.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k : Type*} [Field k]

def rowHom (m c : k) : kˣ →* Posn k where
  toFun := rowOp m c
  map_one' := rowOp_one m c
  map_mul' := rowOp_mul m c

variable {G J N : Type*} [Group G]

structure Offer (G J : Type*) [Group G] where
  center : Finset G
  lists : J → Finset G
  tests : Finset G
  hasOne : 1 ∈ center
  listOne : ∀ j, 1 ∈ lists j
  center_test : center ⊆ tests
  list_test : ∀ j, lists j ⊆ tests

namespace Offer
variable (o : Offer G J)

def output := o.tests.image₂ (· * ·) o.center

theorem test_one : 1 ∈ o.tests := o.center_test o.hasOne

theorem pair_mem {z x : G} (hz : z ∈ o.tests) (hx : x ∈ o.center) :
    z*x ∈ o.output := Finset.mem_image₂.mpr ⟨z,hz,x,hx,rfl⟩

theorem test_mem : o.tests ⊆ o.output := by
  intro z hz
  simpa only [mul_one] using o.pair_mem hz o.hasOne

theorem output_one : 1 ∈ o.output := o.test_mem o.test_one

theorem child_mem (j : J) : o.lists j ⊆ o.output := (o.list_test j).trans o.test_mem

/-- At one stopping node no child minimum is appreciably larger. -/
def Stable (m : Finset G → ℝ) (t : ℝ) : Prop :=
  m o.center ≤ m o.output + t^2 ∧
  ∀ j, m (o.lists j) ≤ m o.output + t^2

end Offer

def Reaches (o : N → Offer G J) : ℕ → Finset G → Prop
  | 0, L => 1 ∈ L
  | n+1, L => ∃ i : N, (o i).output = L ∧ Reaches o n (o i).center ∧
                         ∀ j, Reaches o n ((o i).lists j)

theorem Reaches.one {o : N → Offer G J} {n : ℕ} {L : Finset G}
    (h : Reaches o n L) : 1 ∈ L := by
  cases n with
  | zero => exact h
  | succ _ =>
    obtain ⟨i,rfl,_⟩ := h
    exact (o i).output_one

theorem no_stop_bound (o : N → Offer G J) (m : Finset G → ℝ) (t : ℝ)
    (mx : ∀ L : Finset G, 1 ∈ L → m L ≤ 1) (bad : ∀ i, ¬(o i).Stable m t)
    {n : ℕ} {L : Finset G} (h : Reaches o n L) : m L + n*t^2 ≤ 1 := by
  induction n generalizing L with
  | zero =>
    simpa only [Nat.cast_zero,zero_mul,add_zero] using mx L h.one
  | succ n ih =>
    obtain ⟨i,rfl,hc,hl⟩ := h
    have b := bad i
    unfold Offer.Stable at b
    rw [Nat.cast_succ,add_mul,one_mul]
    by_cases p : m (o i).center ≤ m (o i).output + t^2
    · obtain ⟨j, gt⟩ := not_forall.mp (fun q => b ⟨p,q⟩)
      linarith only [lt_of_not_ge gt, ih (hl j)]
    linarith only [lt_of_not_ge p, ih hc]

/-- This argument uses no compactness over a space of representations. -/
theorem select (o : N → Offer G J) (m : Finset G → ℝ) (t : ℝ)
    (mn : ∀ L : Finset G, 1 ∈ L → 0 ≤ m L)
    (mx : ∀ L : Finset G, 1 ∈ L → m L ≤ 1)
    {n : ℕ} {L : Finset G} (h : Reaches o n L) (depth : 1 < (n:ℝ)*t^2) :
    ∃ i, (o i).Stable m t := by
  by_contra! bad
  have bound := no_stop_bound o m t mx bad h
  linarith only [mn L h.one, depth, bound]

def levels (t : ℝ) : ℕ := ⌊(t^2)⁻¹⌋₊ + 1

theorem levels_spec {t : ℝ} (ht : 0 < t) : 1 < (levels t : ℝ) * t^2 := by
  have hs : 0 < t^2 := by positivity
  rw [← div_lt_iff₀ hs,one_div,levels,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Re-index a finite law on another finite space. -/
def transfer (q : A → ℝ) (f : A → B) : B → ℝ := fun b =>
  ∑ a, if f a = b then q a else 0

theorem transfer_wgt (q : A → ℝ) (f : A → B) (y : B → ℝ) :
    wgt (transfer q f) y = wgt q (y ∘ f) := by
  unfold wgt transfer
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem transfer_law {q : A → ℝ} (hq : IsLaw q) (f : A → B) : IsLaw (transfer q f) := by
  constructor
  · intro b
    exact Finset.sum_nonneg fun a _ => ite_nonneg (hq.nn _) le_rfl
  · simpa only [wgt,Function.comp_apply,mul_one] using
      (transfer_wgt q f (fun _ => 1)).trans (hq.const 1)

def atPoint (x : A) (a : A) : ℝ := if x = a then 1 else 0

theorem atPoint_law (x : A) : IsLaw (atPoint x) := by
  constructor
  · intro a
    unfold atPoint
    split <;> norm_num
  · simp [atPoint]

theorem atPoint_wgt (x : A) (y : A → ℝ) : wgt (atPoint x) y = y x := by
  simp [atPoint,wgt,ite_mul]

#print axioms select
#print axioms levels_spec
#print axioms transfer_law

end ConcreteF.TriEnergy.Tree
