import ResidualFrame

/-!
# Compiling returned field lists to one round of the experiment

The active finite conditions and all archimedean tolerances refer to
the pre-request size. Each returned list reserves its non-unit support,
and these supports must be disjoint. The new reference box is chosen
from the post-request size alone. No bounds on the total number of
places in the final product are used yet.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve MeasureTheory
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.TriEnergy.Residual.Reservation (Bounded Block Pool PoolBound Integral Design)
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4500
set_option maxHeartbeats 1600000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {I X : Type} [Fintype X]
    {S : I → Finset Groundˣ} {pairs : Finset (Ground × Ground)}
    {q C : ℕ} {t : ℝ}

def reserve (P : Finset Place) (S : Finset Groundˣ) : Set ↥P :=
  {v | ∃ a : ↥S, ‖(diagRing P a.val.val).2 v‖ ≠ 1}

structure Batch (P : Finset Place) (S : I → Finset Groundˣ)
    (pairs : Finset (Ground × Ground)) (X : Type) [Fintype X] (t : ℝ) (q C : ℕ) where
  big : primeP ≤ q
  growth : q ≤ C
  pt : 0 < t
  tol : t⁻¹ ≤ q
  old : Arc P
  prior : Set ↥P
  active : Set ↥P
  inc : prior ⊆ active
  nactive : (Finset.univ.filter fun i => i ∈ active).card ≤ E C
  oldSize : Bounded old q
  oldOff : ∀ v, v ∉ prior → old.RingAt v
  base : X → Arc P
  w : X → ℝ
  valid : IsLaw w
  size : ∀ l, Bounded (base l) C
  outside : ∀ l v, v ∉ prior → (base l).RingAt v
  integral : ∀ b ∈ pairs, IntegralAway P b.1 ∧ IntegralAway P b.2
  coefficient : ∀ b ∈ pairs, Capped (diagRing P b.1) C ∧ Capped (diagRing P b.2) C
  regular : ∀ b ∈ pairs, Integral priorᶜ (diagRing P b.1) ∧ Integral priorᶜ (diagRing P b.2)
  count : ∀ i, (S i).card ≤ C
  scalar : ∀ i (a : ↥(S i)), Capped (Lattice.principal P a.val.ne_zero).val C
  inverse : ∀ i (a : ↥(S i)), Capped ((Lattice.principal P a.val.ne_zero)⁻¹).val C
  support : ∀ i (a : ↥(S i)), Supported P a.val.val
  new : ∀ i, reserve P (S i) ⊆ active
  disjoint : Pairwise (Function.onFun Disjoint (fun i => reserve P (S i)))
  arch : ∀ i (a : ↥(S i)) v, ‖(diagRing P a.val.val).1 v-1‖ ≤ ((q:ℝ)^6)⁻¹
  fin : ∀ i (a : ↥(S i)) v, v ∈ prior → ‖(diagRing P a.val.val).2 v-1‖ ≤ ((q:ℝ)^6)⁻¹

namespace Batch
variable (b : Batch P S pairs X t q C)

include b in
theorem post : primeP ≤ C := b.big.trans b.growth

include b in
theorem meshBig : primeP ≤ E C := b.post.trans (E.grows C)

theorem unit (i : I) (a : ↥(S i)) (v : ↥P) (hv : v ∉ reserve P (S i)) :
    ‖(diagRing P a.val.val).2 v‖ = 1 :=
  not_not.mp fun h => hv ⟨a,h⟩

theorem fresh (i : I) (v : ↥P) (hv : v ∈ reserve P (S i)) : v ∉ b.prior := by
  obtain ⟨a,ha⟩ := hv
  intro prior
  have one : (1:ℝ) < q := by linarith only [budget_real b.big]
  exact ha (unit_close ((b.fin i a v prior).trans_lt
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one (by decide)))))

theorem at_finite (i : I) (a : ↥(S i)) (v : ↥P) (hv : v ∉ reserve P (S i)) :
    ‖(diagRing P a.val.val).2 v-1‖ * ‖b.old.d v‖ ≤ b.old.S v := by
  by_cases h : v ∈ b.prior
  · exact finite_request b.big (b.fin i a v h) (b.oldSize.fc v)
      (b.old.hS v) (b.oldSize.fi v) (norm_nonneg _)
  obtain ⟨small,eq⟩ := b.oldOff v h
  rw [eq,sub_eq_add_neg]
  have close := IsUltrametricDist.norm_add_le_max ((diagRing P a.val.val).2 v) (-1)
  rw [unit i a v hv,norm_neg,norm_one,max_self] at close
  exact (mul_le_of_le_one_left (norm_nonneg _) close).trans small

def pool : Clouds P S X where
  N := q
  sites i := reserve P (S i)
  genVal _ a := (diagRing P a.val.val).2
  nz _ a := diag_nonzero P a.val
  dis := b.disjoint
  w := b.w
  valid := b.valid
  base := b.base
  rings l i v h := b.outside l v (b.fresh i v h)

theorem pool_size : PoolBound b.pool C where
  positive := primeP_prime.pos.trans_le b.post
  points := b.size
  gens i a v := (b.scalar i a).2 v
  inverse i a v := by
    change ‖((diagRing P a.val.val).2 v)⁻¹‖ ≤ _
    rw [← diag_inverse P a.val v]
    exact (b.inverse i a).2 v
  count i := by rw [Fintype.card_coe]; exact b.count i
  width := b.growth

def design : GroundDesign P S pairs X t where
  pool := b.pool
  principal _ _ := rfl
  old := b.old
  active := b.active
  reserve := b.new
  oldOff v h := b.oldOff v (fun hv => h (b.inc hv))
  outside l v h := b.outside l v (fun hv => h (b.inc hv))
  coeff l hl := ⟨fun v h => (b.regular l hl).1 v (fun hv => h (b.inc hv)),
    fun v h => (b.regular l hl).2 v (fun hv => h (b.inc hv))⟩
  coeffSites l hl i := ⟨fun v h => (b.regular l hl).1 v (b.fresh i v h),
    fun v h => (b.regular l hl).2 v (b.fresh i v h)⟩
  wide := (tolerable b.big b.pt b.tol).1
  δ := ((q:ℝ)^3)⁻¹
  pos := (tolerable b.big b.pt b.tol).2.1
  small := (tolerable b.big b.pt b.tol).2.2.1
  cost := (tolerable b.big b.pt b.tol).2.2.2
  arch i a v := arch_request b.big (b.arch i a v) (b.oldSize.ac v) (b.old.hR v)
    (b.oldSize.ar v) (b.oldSize.ai v) (norm_nonneg _)
  unit := unit
  fin := b.at_finite
  mesh := modelMesh P b.meshBig
  rate := (model_padded_error b.meshBig b.active b.nactive b.pt
    (b.tol.trans (Nat.cast_le.mpr (b.growth.trans (E.grows C))))).trans
      (by linarith only [b.pt])
  fitOld := fits_of_bound b.meshBig
    (b.oldSize.mono (Nat.cast_le.mpr (b.growth.trans (E.grows C))))
  fit := by
    intro a ha x hx y hy i n l
    have cap := b.coefficient a ha
    have center := b.pool_size.center (χ := diagRing P) (b := a) cap.1 cap.2 hx hy i n l
    exact fits_of_bound b.meshBig
      (center.mono (Nat.cast_le.mpr (round_budget b.post).2.1))

theorem caps : DesignCaps b.design (E C) := by
  have ce : (C:ℝ) ≤ E C := Nat.cast_le.mpr (E.grows C)
  have qe := (Nat.cast_le.mpr b.growth).trans ce
  have large : (q:ℝ)^3 ≤ E C := by
    exact_mod_cast (Nat.pow_le_pow_left b.growth 3).trans (round_budget b.post).2.2
  refine ⟨b.meshBig,inverse_lower b.pt (b.tol.trans qe),inv_anti₀
    (pow_pos (budget_pos b.big) _) large,?_,?_,?_,?_,?_,b.integral,?_,b.support,?_⟩
  · exact fun i => inverse_lower (b.old.hR i) ((b.oldSize.ai i).trans qe)
  · exact fun i => inverse_lower (b.old.hS i) ((b.oldSize.fi i).trans qe)
  · exact fun l i => inverse_lower ((b.base l).hR i) (((b.size l).ai i).trans ce)
  · exact fun l i => inverse_lower ((b.base l).hS i) (((b.size l).fi i).trans ce)
  · intro x hx
    have h : Capped x (Reservation.drawCost C) := b.pool_size.draw hx
    exact h.mono (Nat.cast_le.mpr (round_budget b.post).1)
  · exact fun a ha => ⟨((b.coefficient a ha).1).mono ce,((b.coefficient a ha).2).mono ce⟩
  exact fun i a => (b.inverse i a).mono ce

def next := nextBox P b.meshBig b.active

theorem next_law : b.next.law = b.design.mesh.padded b.design.active := rfl

theorem next_size : Bounded b.next (E (E C)) := next_bounded b.meshBig b.active

#print axioms design
#print axioms caps
#print axioms next_size
end Batch
end ConcreteF.TriEnergy.Residual.FixedField
