import LocalEight

/-!
# Opposite readings on the octahedral system

A version of the four-line test with only seven finite marks. Each
of the four extra colors is naturally opposite one of the four
anchor colors. The directed graph sending an anchor color to its
opposite color must have a two-cycle.

The other labels in the two-ray test are not needed here.
-/

open MeasureTheory Set Filter
open scoped ENNReal
open RationalSections RationalSections.Compactness RationalSections.LabelHeight
open RationalSections.Rooted RationalSections.Rooted.Graph

namespace ConcreteF.Cycle
noncomputable section

abbrev Hue := Fin 4
/-- p, y, x, z are the colors opposite 0, 1, 2, 3 respectively. -/
def two (p y x z : Hue) : Prop :=
    (p = 1 ∧ y = 0) ∨ (p = 2 ∧ x = 0) ∨ (p = 3 ∧ z = 0) ∨
    (y = 2 ∧ x = 1) ∨ (y = 3 ∧ z = 1) ∨ (x = 3 ∧ z = 2)

def norain (a b c d : Hue) : Prop :=
    a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c

def costEq (a : M → Hue) : Prop :=
  let I := part a 1
  let J := part a 2
  let K := part a 3
  charge data (I ∪ J ∪ K) + charge data I + charge data J + charge data K =
    charge data (I ∪ J) + charge data (I ∪ K) + charge data (J ∪ K) + charge data ∅

def read (p y x z : Hue) : M → Hue :=
  ![p,3,2,y,1,x,z]

instance instTwo (p y x z : Hue) : Decidable (two p y x z) := by unfold two; infer_instance
instance instNorain (a b c d : Hue) : Decidable (norain a b c d) := by unfold norain; infer_instance
instance instCost (a : M → Hue) : Decidable (costEq a) := by unfold costEq; dsimp only; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem table :
    ∀ p y x z : Hue,
     norain 3 1 2 p → norain 3 2 y 0 → norain 3 1 x 0 → norain 2 1 z 0 →
     norain x y z 0 → norain 3 x y p → norain 1 x z p → norain 2 y z p →
     ¬ two p y x z → ¬ costEq (read p y x z) := by
  decide +kernel

open scoped Classical

variable {k : Type*} [Field k] {μ : Mass k} {S : Finset (RatFunc k)}
  {o u v : RatFunc k} {l m : k}

theorem zero (h : CorrectOn μ S) (labels : StarIn S o u v l m l)
    (huv : u+v ≠ 0) (hz : parameter (v/(u+v))) (inj : Function.Injective (vertices l m))
    [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, usesThree (x.val ∘ edgeList o l m u v) →
      costEq (x.val ∘ edgeList o l m u v) := by
  let j := edgeList o l m u v
  let w := weight μ j
  have he (T : Finset M) (ht : 4 ≤ T.card) :
      ∑ c, w c * observed (block c) T = graphHeight data (face T) := by
    have eq := height_unique _ T (h.edge_heights labels huv hz inj T ht)
      (polynomial_height _ inj T ht)
    rw [graph_height_apply, eq, show face T Finset.univ = 1 by simp [face], mul_one]
  have n : Fintype.card M = 7 := by simp [M]
  have ha := (from_observations 4 w block (graphHeight data) he
    (graphCost data) (smallGraphCost data)).trans (graph_zero data n)
  have hpos (c : Swatch M) (_h : c ∈ (Finset.univ : Finset (Swatch M))) :
      0 ≤ w c * test (block c) (graphCost data) :=
        mul_nonneg measureReal_nonneg (graph_nef n data _)
  filter_upwards [ConcreteF.observed_positive (μ := μ) j] with x hx
  intro h3
  let c : Swatch M := ⟨x.val ∘ j, h3⟩
  have hzero := ((Finset.sum_eq_zero_iff_of_nonneg hpos).mp ha) c (Finset.mem_univ _)
  have wp : 0 < w c := hx c rfl
  have htest := (mul_eq_zero.mp hzero).resolve_left wp.ne'
  rw [test_apply] at htest
  simp only [graphCost, block] at htest
  change costEq c.val
  unfold costEq
  dsimp only
  apply Nat.cast_injective (R := ℝ)
  push_cast
  linarith


/-- Collinear triples on the list avoid any ordering of the three actives. -/
theorem onLine (h : CorrectOn μ S) {a b c : RatFunc k} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (h0 : H {a,b,c} = 0) :
    ∀ᵐ x ∂μ, norain (x.val a) (x.val b) (x.val c) 0 := by
  have hm := h {a,b,c}
    (Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc)))
  rw [h0,ENNReal.ofReal_zero] at hm
  apply ae_iff.mpr
  refine measure_mono_null (fun x hx => ?_) hm
  change ¬ norain (x.val a) (x.val b) (x.val c) 0 at hx
  change seen _ _
  rw [seen_image]
  simp only [Finset.coe_insert,Finset.coe_singleton,image_insert_eq,image_singleton]
  have hl : ∀ x y z : Hue, ¬ norain x y z 0 →
      ({x,y,z} : Finset Hue) = {1,2,3} := by decide +kernel
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    congrArg (fun U : Finset Hue => (U : Set Hue)) (hl _ _ _ hx)

theorem onSegment (h : CorrectOn μ S) {a b c : RatFunc k} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (r : k) (h0 : c = a + RatFunc.C r*(b-a)) :
    ∀ᵐ x ∂μ, norain (x.val a) (x.val b) (x.val c) 0 := by
  apply onLine h ha hb hc
  have d := on_line a (b-a) 0 1 r
  rw [← h0,map_zero,map_one,zero_mul,one_mul,add_zero,add_sub_cancel] at d
  exact d

set_option maxHeartbeats 600000 in
/-- The two-cycle is forced by the actual reading equations on the seven marks. -/
theorem two_ae (h : CorrectOn μ S) (labels : StarIn S o u v l m l)
    (huv : u+v ≠ 0) (hz : parameter (v/(u+v))) (l0 : l ≠ 0) (l1 : l ≠ 1)
    (m0 : m ≠ 0) (m1 : m ≠ 1) (lm : l ≠ m)
    [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, x.val o = 3 → x.val (o+RatFunc.C l*u) = 1 →
      x.val (o+(1-RatFunc.C l)*v) = 2 →
      two (x.val (o+pivot u v)) (x.val (o+(1-RatFunc.C m)*v)) (x.val (o+RatFunc.C m*u))
      (x.val (o+(RatFunc.C l*RatFunc.C m*u + (1-RatFunc.C l)*(1-RatFunc.C m)*v))) := by
  let X := o+RatFunc.C m*u
  let Y := o+(1-RatFunc.C m)*v
  let Z := o+(RatFunc.C l*RatFunc.C m*u + (1-RatFunc.C l)*(1-RatFunc.C m)*v)
  let b := o+RatFunc.C l*u
  let c := o+(1-RatFunc.C l)*v
  let p := o+pivot u v
  have s1 := onLine h labels.center labels.first labels.third (by
    simpa only [map_zero,zero_mul,add_zero] using on_line o u 0 l m)
  have s2 := onLine h labels.center labels.second labels.fourth (by
    simpa only [map_zero,zero_mul,add_zero,map_sub,map_one] using on_line o v 0 (1-l) (1-m))
  have s3 := onSegment h labels.second labels.first labels.corner m (by ring)
  have s4 := onSegment h labels.third labels.fourth labels.corner (1-l) (by rw [map_sub,map_one]; ring)
  have inj := vertices_inj l m l0 l1 m0 m1 lm
  filter_upwards [h.quartets, zero h labels huv hz inj,s1,s2,s3,s4] with χ hq hcost h1 h2 h3 h4
  intro ho hb hc
  have q1 : norain (χ.val o) (χ.val b) (χ.val c) (χ.val p) :=
    hq.pivot_at labels.center labels.extra l1 labels.first labels.second huv
  have q2 : norain (χ.val o) (χ.val X) (χ.val Y) (χ.val p) :=
    hq.pivot_at labels.center labels.extra m1 labels.third labels.fourth huv
  have q3 : norain (χ.val b) (χ.val X) (χ.val Z) (χ.val p) := by
    apply hq _ labels.first _ labels.third _ labels.corner _ labels.extra ((1-l)/(1-m))
    have hm : (1:RatFunc k)-RatFunc.C m ≠ 0 := by
      rw [← map_one RatFunc.C, ← map_sub]
      exact (map_ne_zero _).mpr (sub_ne_zero.mpr m1.symm)
    rw [map_div₀,map_sub,map_one,map_sub,map_one]
    unfold pivot
    field_simp
    ring
  have q4 : norain (χ.val c) (χ.val Y) (χ.val Z) (χ.val p) := by
    apply hq _ labels.second _ labels.fourth _ labels.corner _ labels.extra (l/m)
    have hm : RatFunc.C m ≠ (0:RatFunc k) := (map_ne_zero _).mpr m0
    rw [map_div₀]
    unfold pivot
    field_simp
    ring
  change χ.val b = 1 at hb
  change χ.val c = 2 at hc
  change norain (χ.val o) (χ.val b) (χ.val X) 0 at h1
  change norain (χ.val o) (χ.val c) (χ.val Y) 0 at h2
  change norain (χ.val c) (χ.val b) (χ.val Z) 0 at h3
  rw [ho,hb,hc] at q1
  rw [ho] at q2
  rw [hb] at q3
  rw [hc] at q4
  rw [ho,hb] at h1
  rw [ho,hc] at h2
  rw [hc,hb] at h3
  by_contra bad
  have ht := table _ _ _ _ q1 h2 h1 h3 h4 q2 q3 q4 bad
  apply ht
  have he : χ.val ∘ edgeList o l m u v = read (χ.val p) (χ.val Y) (χ.val X) (χ.val Z) := by
    funext i
    unfold b at hb
    unfold c at hc
    unfold edgeList
    rw [change_eq _ _ _ _ _ huv]
    fin_cases i <;>
      simp (config := { decide := true }) [chartList,read,p,X,Y,Z,ho,hb,hc]
  rw [he] at hcost
  exact hcost ⟨⟨4,rfl⟩,⟨2,rfl⟩,⟨1,rfl⟩⟩

#print axioms table
#print axioms two_ae
end
end ConcreteF.Cycle
