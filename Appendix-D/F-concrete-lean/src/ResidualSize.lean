import ResidualDesign

/-!
# Uniform size estimates for all translated boxes

The radii at finite places may grow by the factor associated with an
entire list of scalar exponents. This factor has an explicit elementary
bound. Inverse radii do not grow. We bound both outer draws, then every
translated center, using only data from the current round.
-/
open MeasureTheory Set
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.TriEnergy.Residual.Reservation
open Cyclic
variable {A P I B k : Type} {K : P → Type} [∀ v, NormedField (K v)]
    {C Q U V : ℝ}

structure Bounded (F : Block A K) (C : ℝ) : Prop where
  ac : ∀ v, ‖F.c v‖ ≤ C
  ar : ∀ v, F.R v ≤ C
  ai : ∀ v, (F.R v)⁻¹ ≤ C
  fc : ∀ v, ‖F.d v‖ ≤ C
  fr : ∀ v, F.S v ≤ C
  fi : ∀ v, (F.S v)⁻¹ ≤ C

def Cap (x : Space A K) (C : ℝ) := (∀ v, ‖x.1 v‖ ≤ C) ∧ (∀ v, ‖x.2 v‖ ≤ C)

namespace Bounded
variable {F : Block A K}

theorem mono (h : Bounded F U) (le : U ≤ V) : Bounded F V :=
  ⟨fun i => (h.ac i).trans le,fun i => (h.ar i).trans le,fun i => (h.ai i).trans le,
   fun i => (h.fc i).trans le,fun i => (h.fr i).trans le,fun i => (h.fi i).trans le⟩

theorem cap (h : Bounded F U) {x : Space A K} (hx : x ∈ F.carrier) : Cap x (U+U) :=
  ⟨fun i => (F.carrier_arch hx i).trans (add_le_add (h.ac i) (h.ar i)),
   fun i => (F.carrier_fin hx i).trans (add_le_add (h.fc i) (h.fr i))⟩

theorem moved (h : Bounded F U) {p : Space A K} (hp : Cap p V) (v0 : 0 ≤ V) :
    Bounded (F.moved p) (U+V) := by
  have larger := h.mono (le_add_of_nonneg_right (a := U) v0)
  exact ⟨fun i => (norm_sub_le _ _).trans (add_le_add (h.ac i) (hp.1 i)),
    larger.ar,larger.ai,fun i => (norm_sub_le _ _).trans (add_le_add (h.fc i) (hp.2 i)),
    larger.fr,larger.fi⟩

theorem inflated {J : Type} [Fintype J] (h : Bounded F C) (hc : 0 ≤ C) (hq : 1 ≤ Q)
    {T : Set P} {g : J → ∀ v, K v} (nz : ∀ i v, g i v ≠ 0) {N : ℕ}
    (n : Grid J N) (upper : ∀ v, ‖(radiusFactor A T g n).2 v‖ ≤ Q) :
    Bounded (F.inflated T g nz n) (Q*C) := by
  have larger := h.mono (le_mul_of_one_le_left hc hq)
  have q0 := zero_le_one.trans hq
  refine ⟨larger.ac,larger.ar,larger.ai,?_,?_,?_⟩
  · intro v
    rw [Block.inflated,norm_mul]
    exact mul_le_mul (upper v) (h.fc v) (norm_nonneg _) q0
  · intro v
    exact mul_le_mul (upper v) (h.fr v) (F.hS v).le q0
  intro v
  refine le_trans ?_ (larger.fi v)
  exact inv_anti₀ (F.hS v) (le_mul_of_one_le_left (F.hS v).le
    (radiusFactor_lower _ _ nz n v))
end Bounded

theorem Cap.linear [Field k] [∀ v, IsUltrametricDist (K v)] {χ : k →+* Space A K}
    {b : k × k} {x y : Space A K} (cx : Cap x U) (cy : Cap y U)
    (c1 : Cap (χ b.1) C) (c2 : Cap (χ b.2) C) (u0 : 0 ≤ U) (c0 : 0 ≤ C) :
    Cap (linear χ b x y) ((C+C)*U) := by
  constructor
  · intro v
    exact (linear_arch χ b v (cx.1 v) (cy.1 v)).trans
      (mul_le_mul_of_nonneg_right (add_le_add (c1.1 v) (c2.1 v)) u0)
  intro v
  refine (linear_fin χ b v (cx.2 v) (cy.2 v)).trans (max_le ?_ ?_)
  · exact mul_le_mul_of_nonneg_right ((c1.2 v).trans (le_add_of_nonneg_left c0)) u0
  exact mul_le_mul_of_nonneg_right ((c2.2 v).trans (le_add_of_nonneg_left c0)) u0

variable {L : I → Type} [∀ i, Fintype (L i)] [Fintype B]

/-- These inequalities are checked before the target components are
averaged and before the two outer sample points are chosen. -/
structure PoolBound (D : Pool A K L B) (C : ℕ) : Prop where
  positive : 1 ≤ C
  points : ∀ b, Bounded (D.base b) C
  gens : ∀ i l v, ‖D.genVal i l v‖ ≤ C
  inverse : ∀ i l v, ‖(D.genVal i l v)⁻¹‖ ≤ C
  count : ∀ i, Fintype.card (L i) ≤ C
  width : D.N ≤ C

def stretchCost (C : ℕ) := (C^(C+2))^C
def frameCost (C : ℕ) := stretchCost C * C
def drawCost (C : ℕ) := frameCost C + frameCost C
def centerCost (C : ℕ) := frameCost C + (C+C)*drawCost C

namespace PoolBound
variable {D : Pool A K L B} {C : ℕ} (h : PoolBound D C)
include h

theorem factor (i : I) (n : D.Exps i) (v : P) :
    ‖(radiusFactor A (D.sites i) (D.genVal i) n).2 v‖ ≤ stretchCost C := by
  have c : (1:ℝ) ≤ C := by exact_mod_cast h.positive
  refine (radiusFactor_upper _ _ n v c (fun j => h.gens i j v)
    (fun j => h.inverse i j v)).trans ?_
  rw [stretchCost,Nat.cast_pow,Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ c (Nat.add_le_add_right h.width 2)) _).trans
    (pow_le_pow_right₀ (one_le_pow₀ c) (h.count i))

theorem frame (i : I) (n : D.Exps i) (b : B) : Bounded (D.frame i n b) (frameCost C) := by
  have c : (1:ℝ) ≤ C := by exact_mod_cast h.positive
  rw [frameCost,Nat.cast_mul]
  exact (h.points b).inflated (Nat.cast_nonneg _)
    (by rw [stretchCost,Nat.cast_pow,Nat.cast_pow]; exact one_le_pow₀ (one_le_pow₀ c))
    (D.nz i) n (h.factor i n)

theorem draw {x : Space A K} (hx : x ∈ D.domain) : Cap x (drawCost C) := by
  obtain ⟨b,i,n,hx⟩ := D.domain_iff.mp hx
  rw [drawCost,Nat.cast_add]
  exact (h.frame i n b).cap hx

theorem center [Field k] [∀ v, IsUltrametricDist (K v)]
    {χ : k →+* Space A K} {b : k × k}
    (c1 : Cap (χ b.1) C) (c2 : Cap (χ b.2) C)
    {x y : Space A K} (hx : x ∈ D.domain) (hy : y ∈ D.domain)
    (i : I) (n : D.Exps i) (l : B) :
    Bounded ((D.frame i n l).moved (linear χ b x y)) (centerCost C) := by
  rw [centerCost,Nat.cast_add,Nat.cast_mul,Nat.cast_add]
  exact (h.frame i n l).moved
    ((h.draw hx).linear (h.draw hy) c1 c2 (by positivity) (by positivity)) (by positivity)
end PoolBound

#print axioms PoolBound.draw
#print axioms PoolBound.center
end ConcreteF.TriEnergy.Residual.Reservation
