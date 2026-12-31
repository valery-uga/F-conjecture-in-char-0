import LocalEight
import MarksOps

/-!
# Uniform finite-star exclusions on the bounded arithmetic domain

With the center, the two displacement vectors and the three scalar
parameters at depth d, all nine labels are available at depth d+5.
Consequently the exclusions may be used simultaneously without paying a
loss for the number of stars in that domain.
-/
open Set MeasureTheory Filter
open scoped Classical ENNReal
open RationalSections RationalSections.Compactness RationalSections.LabelHeight
open RationalSections.Rooted
noncomputable section
namespace ConcreteF
variable {k : Type*} [Field k] {μ : Mass k} {S : Finset (RatFunc k)}
  {w : k} {d : ℕ} {o u v : RatFunc k} {l m r : k}

/-- Explicit cost for adding all labels including the auxiliary. -/
theorem StarIn.of_ops (ho : o ∈ opSet w d) (hu : u ∈ opSet w d)
    (hv : v ∈ opSet w d) (hl : RatFunc.C l ∈ opSet w d) (hm : RatFunc.C m ∈ opSet w d)
    (hr : RatFunc.C r ∈ opSet w d) : StarIn (opSet w (d+5)) o u v l m r := by
  have rise {x : RatFunc k} {i j : ℕ} (e : x ∈ opSet w i) (h : i ≤ j) :
      x ∈ opSet w j := opSet_mono w h e
  have a {s : k} (hs : RatFunc.C s ∈ opSet w d) :
      o + RatFunc.C s * u ∈ opSet w (d+5) :=
    rise (opSet_add (rise ho (Nat.le_succ _)) (opSet_mul hs hu)) (by omega)
  have b {s : k} (hs : RatFunc.C s ∈ opSet w d) :
      o + (1 - RatFunc.C s) * v ∈ opSet w (d+5) :=
    rise (opSet_add (rise ho (show d ≤ d+2 by omega))
      (opSet_mul (opSet_sub (opSet_one w d) hs) (rise hv (Nat.le_succ _)))) (by omega)
  have ex : pivot u v ∈ opSet w (d+2) :=
    opSet_div (opSet_mul hu hv) (opSet_add hu hv)
  have xs := opSet_mul (opSet_mul hl hm) (rise hu (Nat.le_succ _))
  have ys := opSet_mul (opSet_mul (opSet_sub (opSet_one w d) hl)
    (opSet_sub (opSet_one w d) hm)) (rise hv (show d ≤ d+2 by omega))
  refine ⟨rise ho (by omega), rise (opSet_add (rise ho (show d ≤ d+2 by omega)) ex)
    (by omega), a hl, b hl, a hm, b hm, a hr, b hr, ?_⟩
  exact opSet_add (rise ho (show d ≤ d+4 by omega)) (opSet_add (rise xs (Nat.le_succ _)) ys)

/-- The eight-point exclusion at a specified depth, for all namings.
The directions can belong to an arbitrary frame if the displayed ratio
is a degree-one parameter. -/
def ExcludesOn (T : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) : Prop :=
  ∀ o ∈ T, ∀ u ∈ T, ∀ v ∈ T, ∀ l : k, RatFunc.C l ∈ T →
  ∀ m : k, RatFunc.C m ∈ T → ∀ r : k, RatFunc.C r ∈ T →
  u+v ≠ 0 → parameter (v/(u+v)) →
  l ≠ 0 → l ≠ 1 → m ≠ 0 → m ≠ 1 → l ≠ m → r ≠ 1 →
  ∀ p : Paint, ¬eight (p.val ∘ χ) o u v l m r

theorem ExcludesOn.linear {χ : RatFunc k → Fin 4} (ex : ExcludesOn S χ)
    (ho : o ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hl : RatFunc.C l ∈ S) (hm : RatFunc.C m ∈ S) (hr : RatFunc.C r ∈ S)
    (hu' : isSection u) (hv' : isSection v) (ind : independent u v)
    (l0 : l ≠ 0) (l1 : l ≠ 1) (m0 : m ≠ 0) (m1 : m ≠ 1)
    (lm : l ≠ m) (r1 : r ≠ 1) :
    ∀ p : Paint, ¬eight (p.val ∘ χ) o u v l m r :=
  ex o ho u hu v hv l hl m hm r hr ind.pair.2 (ind.param hu' hv') l0 l1 m0 m1 lm r1

theorem CorrectOn.excludes [IsFiniteMeasure μ] (h : CorrectOn μ S) (T : Finset (RatFunc k))
    (labels : ∀ o ∈ T, ∀ u ∈ T, ∀ v ∈ T, ∀ l : k, RatFunc.C l ∈ T →
      ∀ m : k, RatFunc.C m ∈ T → ∀ r : k, RatFunc.C r ∈ T → StarIn S o u v l m r) :
    ∀ᵐ x ∂μ, ExcludesOn T x.val := by
  have pts := T.finite_toSet.countable
  have cs := (T.finite_toSet.preimage RatFunc.C_injective.injOn).countable
  unfold ExcludesOn
  refine (ae_ball_iff pts).mpr fun o ho => (ae_ball_iff pts).mpr fun u hu =>
    (ae_ball_iff pts).mpr fun v hv => (ae_ball_iff cs).mpr fun l hl =>
    (ae_ball_iff cs).mpr fun m hm => (ae_ball_iff cs).mpr fun r hr => ?_
  refine ae_all_iff.mpr fun huv => ae_all_iff.mpr fun hz =>
    ae_all_iff.mpr fun l0 => ae_all_iff.mpr fun l1 => ae_all_iff.mpr fun m0 =>
    ae_all_iff.mpr fun m1 => ae_all_iff.mpr fun lm => ae_all_iff.mpr fun r1 => ?_
  exact h.forbidden_eight (labels o ho u hu v hv l hl m hm r hr) huv hz l0 l1 m0 m1 lm r1

theorem CorrectOn.excludes_ops [IsFiniteMeasure μ] (h : CorrectOn μ S)
    (hs : opSet w (d+5) ⊆ S) : ∀ᵐ x ∂μ, ExcludesOn (opSet w d) x.val :=
  (h.mono hs).excludes _ fun _ ho _ hu _ hv _ hl _ hm _ hr => StarIn.of_ops ho hu hv hl hm hr

theorem CorrectOn.local_rules [IsFiniteMeasure μ] (h : CorrectOn μ S)
    (hs : opSet w (d+5) ⊆ S) :
    ∀ᵐ x ∂μ, QuartetsOn S x.val ∧ LinesOn S x.val ∧ ExcludesOn (opSet w d) x.val := by
  filter_upwards [h.quartets,h.lines,h.excludes_ops hs] with x hq hl he
  exact ⟨hq,hl,he⟩

#print axioms StarIn.of_ops
#print axioms ExcludesOn.linear
#print axioms CorrectOn.excludes
#print axioms CorrectOn.excludes_ops
#print axioms CorrectOn.local_rules
end ConcreteF
