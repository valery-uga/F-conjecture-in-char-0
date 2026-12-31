import MoveVertexSecond
import Family
import MarksBudgetDepth
import StarsScalarCost

/-!
# Depth, numbers of tests, and the concrete-field reduction

One E-step from the initial size u bounds the integers, requested
pairs of anchors, and transformed marks before the calls to Note D.
After those calls the returned sets of additional witnesses are
joined by a single finite union with an explicit cardinality estimate.
-/

open scoped Classical
open ExplicitCurve
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.MoveVertex

variable {k : Type*} [Field k] {u d b : ℕ} {w : k}
    {x y z : k × k} {g : Posn k} {B C D : Color}

private theorem powE (hu : 100 ≤ u) {i : ℕ} (hi : i ≤ 125) :
    u^i ≤ E u :=
  (Row.Sc.pow_le_P hu hi).trans (Budget.ground_le_E u)

theorem overhead (hu : 100 ≤ u) : 4*u + repeats u + 22 ≤ u^2 := by
  unfold repeats
  nlinarith [Nat.mul_le_mul_right u hu]

theorem depth_le (hu : 100 ≤ u) : 4*u + repeats u + 22 ≤ E u :=
  (overhead hu).trans (powE hu (by decide))

theorem repeat_four_le (hu : 100 ≤ u) : (repeats u)^4 ≤ u^8 := by
  have h := overhead hu
  have r : repeats u ≤ u^2 := by omega
  exact (Nat.pow_le_pow_left r 4).trans_eq (by ring)

theorem exponent_lower (u : ℕ) : 9 ≤ exponent u := by
  unfold exponent
  omega

theorem exponent_le (hu : 100 ≤ u) : exponent u ≤ u^10 := by
  have h1 : Nat.clog 2 (8*(repeats u)^4*u) ≤ 8*(repeats u)^4*u :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have h2 := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 8 (repeat_four_le hu))
  have h3 := Nat.mul_le_mul_right (u^9) hu
  have h4 : 1 ≤ u^9 := Nat.pow_pos (by omega)
  unfold exponent
  nlinarith

theorem inverse_price (hu : 100 ≤ u) : 4^exponent u ≤ E u := by
  have up : 0 < u := by omega
  have s : 2*exponent u ≤ u^20 := by
    calc
      _ ≤ u * u^10 := Nat.mul_le_mul (by omega) (exponent_le hu)
      _ = u^11 := by ring
      _ ≤ u^20 := Nat.pow_le_pow_right up (by decide)
  apply Nat.le_trans _ (Budget.ground_le_E u)
  calc
    _ = 2^(2*exponent u) := by rw [pow_mul]; rfl
    _ ≤ 2^(u^20) := Nat.pow_le_pow_right (by decide) s
    _ ≤ 2^(2^(u^20)) := Nat.lt_two_pow_self.le
    _ ≤ P u := Nat.lt_two_pow_self.le

theorem first_budget (hu : 100 ≤ u) :
    4*u+repeats u+22 ≤ E u ∧ (repeats u)^4 ≤ E u ∧
    9 ≤ exponent u ∧ exponent u ≤ E u ∧ 4^exponent u ≤ E u ∧
    (tolerance u)⁻¹ ≤ (E u:ℝ) := by
  refine ⟨depth_le hu, (repeat_four_le hu).trans (powE hu (by decide)),
    exponent_lower _, (exponent_le hu).trans (powE hu (by decide)), inverse_price hu,?_⟩
  rw [tolerance,inv_inv]
  exact_mod_cast inverse_price hu

theorem growing_card (hu : 100 ≤ u) (hb : u ≤ b) :
    3+2*(repeats u)^2+(repeats u)^4*b ≤ E b := by
  have h : 100 ≤ b := hu.trans hb
  have r : 0 < repeats u := by unfold repeats; omega
  have e : (repeats u)^4 ≤ b^8 := (repeat_four_le hu).trans (Nat.pow_le_pow_left hb _)
  have f := (Nat.pow_le_pow_right r (by decide : 2 ≤ 4)).trans e
  have m := Nat.mul_le_mul_right b e
  have b1 : 1 ≤ b^8 := Nat.pow_pos (by omega)
  have b2 : b^8 ≤ b^9 := Nat.pow_le_pow_right (by omega) (by decide)
  have b3 := Nat.mul_le_mul_right (b^9) h
  exact Nat.le_trans (by nlinarith) (powE h (by decide : 10 ≤ 125))

theorem initial_depth (hx : Bdd w u x) (hy : Bdd w u y) (hz : Bdd w u z)
    (hu : 100 ≤ u) {a : k × k} (ha : a ∈ initial x y z (repeats u)) :
    Bdd w (E u) a := by
  have eq := depth_le hu
  let F : Programs k := fun _ => ∅
  exact candidates_depth hx hy hz (P:=F) (by omega) (fun _ _ _ h => (Finset.notMem_empty _ h).elim)
    _ (Finset.mem_union_left _ ha)

theorem input_depth (hx : Bdd w u x) (hy : Bdd w u y) (hz : Bdd w u z)
    (hg : small w u g) (hu : 100 ≤ u)
    {a : k × k} (ha : a ∈ initial x y z (repeats u)) :
    g (sec a) ∈ opSet w (E u) := by
  have hd := depth_le hu
  rcases Finset.mem_union.mp ha with h|h
  · rcases Finset.mem_union.mp h with h|h
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact sec_in_chart hg hx (by omega)
      · exact sec_in_chart hg hy (by omega)
      · exact sec_in_chart hg hz (by omega)
    · exact opSet_mono _ (by omega) (hg.act (side_depth hx hy hz h).sec_mem)
  · exact opSet_mono _ (by omega) (hg.act (side_depth hx hz hy h).sec_mem)

theorem candidate_marks (hx : Bdd w u x) (hy : Bdd w u y) (hz : Bdd w u z)
    (hg : small w u g) (hu : 100 ≤ u) (hb : E u ≤ b)
    {P : Programs k} (pc : ∀ q ∈ usable x y z (repeats u), ∀ a ∈ P q, Bdd w b a) :
    ∀ a ∈ candidates x y z (repeats u) P, g (sec a) ∈ opSet w (E b) := by
  have h := (E.grows _).trans hb
  have eh := (depth_le hu).trans hb
  have eb := depth_le (hu.trans h)
  intro a ha
  exact opSet_mono _ (by omega) (hg.act (candidates_depth hx hy hz (by omega) pc a ha).sec_mem)

theorem ground_large (hu : primeP ≤ u) : 100 ≤ u :=
  (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans hu)

/-- Data prepared without a table. This includes actual inputs of
the second stage, not just a recurrence for their sizes. -/
theorem prepared {x y z : Ground × Ground} {g : Posn Ground}
    (hu : primeP ≤ u) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y)
    (hz : Bdd omegaK u z) (hg : small omegaK u g)
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) :
    (usable x y z (repeats u)).card ≤ E u ∧ (tolerance u)⁻¹ ≤ (E u:ℝ) ∧
    (∀ i : Fin (repeats u), small omegaK (E u) (conjugate g x y z i) ∧
      small omegaK (E u) (conjugate g x z y i)) ∧
    (∀ a ∈ initial x y z (repeats u), g (sec a) ∈ opSet omegaK (E u)) ∧
    (∀ q ∈ usable x y z (repeats u),
      Bdd omegaK (E u) q.1 ∧ Bdd omegaK (E u) q.2 ∧ q.1 ≠ y ∧ q.2 ≠ z ∧
      q.1.1 ≠ x.1 ∧ q.2.1 ≠ x.1 ∧
      (∃ a : Ground, sec q.1 = sec x + RatFunc.C a * (sec y - sec x)) ∧
      (∃ b : Ground, sec q.2 = sec x + RatFunc.C b * (sec z - sec x))) := by
  have m := ground_large hu
  have c := first_budget m
  refine ⟨(usable_card _ _ _ _).trans c.2.1,c.2.2.2.2.2,
    fun i => ⟨(conjugate_small hg hx hy hz i).mono c.1,
      (conjugate_small hg hx hz hy i).mono c.1⟩,
    fun _ h => input_depth hx hy hz hg m h,?_⟩
  intro q hq
  have h := c.1
  obtain ⟨l,r⟩ := pair_depth hx hy hz hq
  exact ⟨l.mono (by omega),r.mono (by omega),pair_input hxy hxz hq⟩

/-- The concrete-field version with the estimates for the two-ray lists
supplied separately. Neither P nor any extra-label choice depends on the
table or its observed colors. -/
theorem ground_second {x y z : Ground × Ground} {g : Posn Ground}
    (hu : primeP ≤ u) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y)
    (hz : Bdd omegaK u z) (hg : small omegaK u g)
    (n : named B C D) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1)
    (P : Programs Ground) (hb : E u ≤ b)
    (pc : ∀ q ∈ usable x y z (repeats u), (P q).card ≤ b)
    (pm : ∀ q ∈ usable x y z (repeats u), ∀ a ∈ P q, Bdd omegaK b a) :
    let F := candidates x y z (repeats u) P
    F.card ≤ 3+2*(repeats u)^2+(repeats u)^4*b ∧ F.card ≤ E b ∧
    (∀ a ∈ F, Bdd omegaK b a ∧ g (sec a) ∈ opSet omegaK (E b)) ∧
    ∀ (T : Table Ground) {d : ℕ}, T.tests omegaK d → (T.expand omegaK d).card ≤ 2*T.core.card →
       E u ≤ d → TwoRayHyp T x y z g B C D (repeats u) P (tolerance u) →
       mass T.wt (fun i => fail x y z g B C D F (T.colors i)) < (u:ℝ)⁻¹ := by
  have m := ground_large hu
  have de := depth_le m
  have card := candidates_card pc
  refine ⟨card,card.trans (growing_card m ((E.grows _).trans hb)),
    fun a ha => ⟨candidates_depth hx hy hz (by omega) pm a ha,
      candidate_marks hx hy hz hg m hb pm _ ha⟩,?_⟩
  intro T d test size h two
  exact second_point T test size hx hy hz hg (de.trans h) (by omega) n hxy hxz two

#print axioms first_budget
#print axioms prepared
#print axioms ground_second
end ConcreteF.MoveVertex
