import FRPoleReturn

/-!
# A finite implication from missing colors to all the period tests

A single union is taken over two comparison choices, two centers,
the anchor line, a ratio of constants, the local base lift and the
common digit word. All terms are charged at the same predetermined
precision. There is no dependency of the comparison list on the
coloring. The hypothesis HorizontalAt is the group-witness input.
-/

open scoped Classical BigOperators
open ConcreteF.Motions ConcreteF.Final ConcreteF.Final.PoleData
open RationalSections.LabelHeight RationalSections.Compactness
open RatFunc (X)
noncomputable section
namespace ConcreteF

namespace Final.PoleData

abbrev Check (R A C : Type*) [Fintype R] :=
  (Bool × (A × A × A)) × (R × Word R (Arguments C A)) × Bool × Bool

variable {R k A C : Type*} [Field k] [CommRing R] [CommRing A]
    [Fintype R] [Fintype A] [Fintype C]

def pair (P : PoleData R k (Arguments C A)) (u : A → k) (d : C → k)
    (ξ : k) (t : C) (q : Check R A C) :=
  PolePair.compare q.1.1 (d t) (ratioAt u q.1.2)
    (P.b q.2.1.1 + P.shift ξ q.2.1.2) q.2.2.1

omit [CommRing A] in
theorem pair_regular {P : PoleData R k (Arguments C A)} {u : A → k}
    {d : C → k} {ξ : k} {t : C}
    (ne : ∀ z, d t - endpoint k z ≠ 0) (ok : P.regularOffset u d ξ) (q : Check R A C) :
    (P.pair u d ξ t q).Regular :=
  PolePair.regular_compare (ne _) (ok _ _ _ _ _) _

omit [CommRing A] in
@[simp] theorem pair_c (P : PoleData R k (Arguments C A)) (u : A → k) (d : C → k)
    (ξ : k) (t : C) (q : Check R A C) : (P.pair u d ξ t q).c = d t :=
  PolePair.compare_c _ _ _ _ _

end Final.PoleData

namespace Table
variable {R k A C : Type*} [Field k] [CommRing R] [CommRing A]
    [Fintype R] [Fintype A] [Fintype C]
    (T : Table k) {w : k} {n : ℕ}
    (P : PoleData R k (Arguments C A)) (π : A →+* R)
    (u : A → k) (d : C → k) (ξ : k) (t : C)

theorem probe_obstruction (h : T.tests w n) (ne : ∀ z, d t - endpoint k z ≠ 0)
    (ok : P.regularOffset u d ξ)
    (list : ∀ q, (P.pair u d ξ t q).Listed (opSet w n))
    {i : T.Active} (pos : 0 < T.wt i) (miss : MissingOn (d t) (opSet w n) (T.colors i))
    (bad : ¬ T.candidate P π u d ξ i t) :
    ∃ q : Check R A C, (P.pair u d ξ t q).Obstruction q.2.2.2 (T.colors i) := by
  by_contra no
  apply bad
  intro p names z y hy r a
  let b := P.b r + P.shift ξ a
  by_contra fail
  have lab (j : Bool) :
      (PolePair.compare z (d t) (ratioAt u y) b j).Listed (opSet w n) :=
    list ((z,y),(r,a),j,false)
  have h0 : p.val (T.colors i 0) = 2 := by simpa [constantAt] using names.1
  have h1 : p.val (T.colors i 1) = 3 := by simpa [constantAt] using names.2.1
  obtain ⟨j,k,hit⟩ := PolePair.comparison ((T.law h).quartets T.wt_nn i pos)
    (ne z) (ok z t y r a) miss lab p h0 h1 hy.2 fail
  exact no ⟨((z,y),(r,a),j,k),hit⟩

private theorem positive_only (E : T.Active → Prop) :
    mass T.wt E = mass T.wt (fun i => 0 < T.wt i ∧ E i) := by
  apply Finset.sum_congr rfl
  intro i _
  rcases (T.wt_nn i).eq_or_lt with z|p
  · simp only [← z,zero_mul]
  simp only [p,true_and]

/-- Loss from all failed periods for one place and one pole. All
horizontal witnesses concern one earlier regular certificate E. -/
theorem force_periods (h : T.tests w n) (ne : ∀ z, d t - endpoint k z ≠ 0)
    (ok : P.regularOffset u d ξ)
    (list : ∀ q, (P.pair u d ξ t q).Listed (opSet w n))
    (E : T.Active → Prop) {b : ℝ} (pos : 0 < b) (le : b ≤ 1)
    (inputs : ∀ q : Check R A C,
      let D := P.pair u d ξ t q
      T.HorizontalAt E b (RatFunc.C (D.center q.2.2.2)) (D.u q.2.2.2) (D.w q.2.2.2)
        (opSet w n)) :
    mass T.wt (fun i => E i ∧ MissingOn (d t) (opSet w n) (T.colors i) ∧
      ¬T.candidate P π u d ξ i t) ≤ (Fintype.card (Check R A C) : ℝ) * (8*b) := by
  let fail (q : Check R A C) := T.rayEvent E (P.pair u d ξ t q) q.2.2.2 (opSet w n)
  rw [T.positive_only]
  refine le_trans (Odd.finite_union T.wt T.wt_nn _ fail ?_) ?_
  · rintro i ⟨hi,e,miss,bad⟩
    obtain ⟨q,hit⟩ := T.probe_obstruction P π u d ξ t h ne ok list hi miss bad
    exact ⟨q,e,hit,by rw [pair_c]; exact miss⟩
  refine le_trans (Finset.sum_le_sum fun q _ =>
    T.ray_mass q.2.2.2 (pair_regular ne ok q) pos le (inputs q)) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- The numerical form with a fixed requested cost, using a denominator
one larger than the actual number of checks. -/
theorem force_at_loss (h : T.tests w n) (ne : ∀ z, d t - endpoint k z ≠ 0)
    (ok : P.regularOffset u d ξ)
    (list : ∀ q, (P.pair u d ξ t q).Listed (opSet w n))
    (E : T.Active → Prop) {ε : ℝ} (pos : 0 < ε) (le : ε ≤ 1)
    (inputs : ∀ q : Check R A C,
      let D := P.pair u d ξ t q
      T.HorizontalAt E (ε/(8*((Fintype.card (Check R A C) : ℝ)+1)))
        (RatFunc.C (D.center q.2.2.2)) (D.u q.2.2.2) (D.w q.2.2.2) (opSet w n)) :
    mass T.wt (fun i => E i ∧ MissingOn (d t) (opSet w n) (T.colors i) ∧
      ¬T.candidate P π u d ξ i t) ≤ ε := by
  let m : ℝ := Fintype.card (Check R A C)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have b : ε / (8*(m+1)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine (T.force_periods P π u d ξ t h ne ok list E (by positivity) b inputs).trans ?_
  change m * (8 * (ε/(8*(m+1)))) ≤ ε
  field_simp
  linarith

#print axioms probe_obstruction
#print axioms force_periods
#print axioms force_at_loss
end Table
end ConcreteF
