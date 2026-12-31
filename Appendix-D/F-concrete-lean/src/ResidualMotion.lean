import ResidualComponents

/-!
# Refining and translating the list laws

A common mesh suffices for all centers obtained from the two outer
samples. Bounds for the small displacements depend only on the
undilated target radii, since all finite-place radii are enlarged and
all complex-place radii are unchanged.
-/
open MeasureTheory Set Metric
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.TriEnergy.Residual.Reservation
open Cyclic

variable {A P I B J : Type} {K : P → Type} [∀ v, NormedField (K v)] {L : I → Type}
    [Fintype B] [∀ i, Fintype (L i)] [Fintype A] [Fintype P]
    [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)]
    [∀ v, IsUltrametricDist (K v)]
    {t δ : ℝ}

def Block.Fits (F : Block A K) (M : BoxMesh A K) := M.Admits F.c F.R F.d F.S

theorem Block.refine (F : Block A K) (M : BoxMesh A K) (T : M.Net)
    (U : Set P) {D : J → Space A K → Space A K} (fit : F.Fits M)
    (off : ∀ v, v ∉ U → F.RingAt v)
    (le : (26*Fintype.card A + 2*(Finset.univ.filter (fun i => i ∈ U)).card)*M.a ≤ t)
    (incl : ∀ s : M.Index T, ∃ j, ∀ x, D j x = M.paddedMultiplier T U s * x) :
    Split t D F.law (M.padded U) := M.padded_split T U F.hS fit off le incl

namespace Pool
variable (D : Pool A K L B)

theorem refine (M : BoxMesh A K) (T : M.Net) (U : Set P)
    {Y : J → Space A K → Space A K} (active : ∀ i, D.sites i ⊆ U)
    (outside : ∀ b v, v ∉ U → (D.base b).RingAt v)
    (le : (26*Fintype.card A + 2*(Finset.univ.filter (fun i => i ∈ U)).card)*M.a ≤ t)
    (incl : ∀ s : M.Index T, ∃ j, ∀ x, Y j x = M.paddedMultiplier T U s * x)
    (i : I) (p : Space A K) (hp : Integral Uᶜ p)
    (fit : ∀ n b, ((D.frame i n b).moved p).Fits M) :
    Split t Y (shiftBy (D.part i) p) (M.padded U) := by
  rw [D.part_shift]
  refine Split.mixture _ fun n => Split.mixture _ fun b =>
    ((D.frame i n b).moved p).refine M T U (fit n b) ?_ le incl
  exact fun v hv => (D.frame i n b).moved_ring (D.frame_ring active outside i n b v hv)
    (hp v hv)

theorem move (i : I) (h0 : 0 < δ) (h1 : δ < 1/10)
    (le : 12*Fintype.card A*δ ≤ t) (z : Space A K)
    (arch : ∀ b v, ‖z.1 v‖ ≤ δ*(D.base b).R v)
    (fin : ∀ b v, ‖z.2 v‖ ≤ (D.base b).S v) :
    TV t (D.part i) (shiftBy (D.part i) z) := by
  rw [D.part_eq,shiftBy_mixture]
  apply TV.mixture_const
  intro n
  rw [shiftBy_mixture]
  refine TV.mixture_const _ fun b =>
    (D.frame i n b).small_move h0 h1 le z (arch b) ?_
  intro v
  exact (fin b v).trans (le_mul_of_one_le_left ((D.base b).hS v).le
    (radiusFactor_lower _ _ (D.nz i) n v))

end Pool

section Displacement
variable {k : Type} [Field k] (χ : k →+* Space A K) (j : k →+ Space A K)

def linear (χ : k →+* Space A K) (a : k × k) (x y : Space A K) :=
  χ a.1*x + χ a.2*y

omit [Fintype A] [Fintype P] [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)]
  [∀ v, BorelSpace (K v)] [∀ v, IsUltrametricDist (K v)] in
theorem displacement (comm : ∀ a b, j (a*b) = χ a*j b)
    (a : k × k) (r : Space A K → k) (x y : Space A K) :
    j (a.1*r x + a.2*r y) - linear χ a x y =
      linear χ a (j (r x)-x) (j (r y)-y) := by
  rw [map_add,comm,comm,linear,linear,mul_sub,mul_sub]
  abel

omit [Fintype A] [Fintype P] [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)]
  [∀ v, BorelSpace (K v)] in
theorem linear_integral (a : k × k) {T : Set P} {x y : Space A K}
    (ha : Integral T (χ a.1)) (hb : Integral T (χ a.2))
    (hx : Integral T x) (hy : Integral T y) : Integral T (linear χ a x y) :=
  (ha.mul hx).add (hb.mul hy)

omit [Fintype A] [Fintype P] [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)]
  [∀ v, BorelSpace (K v)] [∀ v, IsUltrametricDist (K v)] in
theorem linear_arch (a : k × k) {x y : Space A K} (v : A) {d : ℝ}
    (hx : ‖x.1 v‖ ≤ d) (hy : ‖y.1 v‖ ≤ d) :
    ‖(linear χ a x y).1 v‖ ≤ (‖(χ a.1).1 v‖ + ‖(χ a.2).1 v‖)*d := by
  rw [add_mul]
  refine (norm_add_le ((χ a.1).1 v*x.1 v) ((χ a.2).1 v*y.1 v)).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

omit [Fintype A] [Fintype P] [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)]
  [∀ v, BorelSpace (K v)] in
theorem linear_fin (a : k × k) {x y : Space A K} (v : P) {d : ℝ}
    (hx : ‖x.2 v‖ ≤ d) (hy : ‖y.2 v‖ ≤ d) :
    ‖(linear χ a x y).2 v‖ ≤ max (‖(χ a.1).2 v‖*d) (‖(χ a.2).2 v‖*d) := by
  refine (IsUltrametricDist.norm_add_le_max ((χ a.1).2 v*x.2 v)
    ((χ a.2).2 v*y.2 v)).trans ?_
  rw [norm_mul,norm_mul]
  exact max_le_max (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

theorem Pool.displacement_cost (D : Pool A K L B)
    (comm : ∀ a b, j (a*b) = χ a*j b)
    (a : k × k) (r : Space A K → k) (i : I) (x y : Space A K)
    (h0 : 0 < δ) (h1 : δ < 1/10) (le : 12*Fintype.card A*δ ≤ t)
    {d : A → ℝ} {e : P → ℝ}
    (ac : ∀ x v, ‖x.1 v - (j (r x)).1 v‖ ≤ d v)
    (fc : ∀ x v, ‖x.2 v - (j (r x)).2 v‖ ≤ e v)
    (arch : ∀ b v, (‖(χ a.1).1 v‖ + ‖(χ a.2).1 v‖)*d v ≤ δ*(D.base b).R v)
    (fin : ∀ b v, max (‖(χ a.1).2 v‖*e v) (‖(χ a.2).2 v‖*e v) ≤ (D.base b).S v) :
    TV t (D.part i) (shiftBy (D.part i)
      (j (a.1*r x + a.2*r y) - linear χ a x y)) := by
  rw [displacement χ j comm]
  refine D.move i h0 h1 le _ ?_ ?_
  · intro b v
    apply le_trans _ (arch b v)
    apply linear_arch
    · rw [Prod.fst_sub,Pi.sub_apply,norm_sub_rev]
      exact ac x v
    rw [Prod.fst_sub,Pi.sub_apply,norm_sub_rev]
    exact ac y v
  intro b v
  apply le_trans _ (fin b v)
  apply linear_fin
  · rw [Prod.snd_sub,Pi.sub_apply,norm_sub_rev]
    exact fc x v
  rw [Prod.snd_sub,Pi.sub_apply,norm_sub_rev]
  exact fc y v
end Displacement

#print axioms Pool.refine
#print axioms Pool.displacement_cost
end ConcreteF.TriEnergy.Residual.Reservation
