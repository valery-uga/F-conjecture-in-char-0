import TwoCenterAverage
import TwoCenterCost
import VecClipTwo

/-!
# Exclusion of two nearly dilation-invariant witnesses

A bounded-depth test at two centers forces the part of an event
covered by both witnesses to have mass at most 1/u. The event is
assumed to pass the finite row translation exclusion at loss 1/u¹².
-/

open scoped Classical
open ConcreteF.TriEnergy ConcreteF.Final
noncomputable section
namespace ConcreteF.TwoCenter

variable {k : Type*} [Field k] [CharZero k] (T : Table k)
    {w : k} {x h : RatFunc k} {u t : ℕ}

theorem exclusion_at {a J : ℕ} {v e η : ℝ}
    (hv : 2048 ≤ v) (he : 0 < e) (he1 : e ≤ 1) (pay : 1 < (J:ℝ)*e^2)
    (small : e ≤ (v^8)⁻¹) (rate : 4*e ≤ η)
    {A : T.Active → Prop}
    (test : TranslationExclusion T A (shifts w a h) ((v^12)⁻¹) η)
    {f g : T.Point → ℝ} (hf : FiniteVec T f) (hg : FiniteVec T g)
    (nf : 0 ≤ f) (ng : 0 ≤ g) (bf : rootNorm T f ≤ 1) (bg : rootNorm T g ≤ 1)
    (ug : ∀ i, g i ≤ 1)
    (df : ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w (a+7*J) →
      rootNorm T (shift T (dilation x r) f-f) ≤ e^2)
    (dg : ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w (a+7*J) →
      rootNorm T (shift T (dilation (x+h) r) g-g) ≤ e^2) :
    mass T.wt (fun i => A i ∧ 1/8 ≤ f (row T T.core i) ∧ 1/8 ≤ g (row T T.core i)) ≤ v⁻¹ := by
  obtain ⟨d,lo,cap,q,hq,tr,di⟩ := moving_average T w h (x+h) a J hg bg he he1 pay dg
  obtain ⟨c,r,hr,rel⟩ := ratios w d x h
  let s := fun i : ↥(shifts w d h) => i.val
  let b := avgShift T q s g
  have hb : FiniteVec T b := finiteVec_avgShift T q s hg
  have nb : 0 ≤ b := avgShift_nn T hq s ng
  have bb : rootNorm T b ≤ 1 := (rootNorm_mix_shift_le T hq s hg).trans bg
  have ub (i) : b i ≤ 1 := hq.le (fun j => ug (T.act (s j)⁻¹ i))
  have db (m) (hm : m ∈ shifts w a h) : rootNorm T (shift T m b-b) ≤ η :=
    (tr _ (shifts_mono lo hm)).trans rate
  have hbnd := (test b hb nb ub bb db).trans_le (high_cost hv)
  have v0 : 0 < v := by linarith only [hv]
  have high := high_on_event_lt T A b (by positivity : 0 < (1/8:ℝ)/(2*v^4)) hbnd
  have sq : e^2 ≤ 4*e := by nlinarith
  have low := two_centers T hq s (fun i => dilation x (r i)) (fun i => dilation (x+h) (r i))
    (Row.motion h c) rel hf hg nf ng bf bg (by norm_num : (0:ℝ) < 1/8)
    (by positivity : (0:ℝ) < v^4)
    (fun i => (df _ (opSet_mono w cap (hr i))).trans sq)
    (fun i => (dg _ (opSet_mono w cap (hr i))).trans sq)
    (fun i => di _ (hr i)) (fun i => tr _ i.property)
  let miss := clipEvent T f g b (1/8) (v^4)
  let hit := fun i => A i ∧ (1/8:ℝ)/(2*v^4) ≤ b (row T T.core i)
  have inc (i : T.Active) (hi : A i ∧ 1/8 ≤ f (row T T.core i) ∧ 1/8 ≤ g (row T T.core i)) :
      miss i ∨ hit i := by
    rcases lt_or_ge (b (row T T.core i)) ((1/8:ℝ)/(2*v^4)) with m|m
    · exact Or.inl ⟨hi.2.1,hi.2.2,m⟩
    · exact Or.inr ⟨hi.1,m⟩
  exact (mass_mono T.wt_nn inc).trans ((mass_union_le T.wt_nn miss hit).trans
    ((add_le_add (low.trans (clip_cost hv small)) high.le).trans_eq (by ring)))

omit [CharZero k] in
theorem tests_eq (w : k) (t : ℕ) (h : RatFunc k) :
    Row.tests w t h = shifts w (limit t) h := by
  unfold Row.tests Row.requests shifts limit
  rfl

omit [CharZero k] in
theorem restrict_drift {D d : ℕ} {e : ℝ} (cost : d ≤ D) (rate : (D:ℝ)⁻¹ ≤ e^2)
    {f : T.Point → ℝ}
    (df : ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w D →
      rootNorm T (shift T (dilation x r) f-f) ≤ (D : ℝ)⁻¹) :
    ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w d →
      rootNorm T (shift T (dilation x r) f-f) ≤ e^2 :=
  fun r hr => (df r (opSet_mono w cost hr)).trans rate

theorem exclusion (hu : 2048 ≤ u) (ut : u ≤ t) {A : T.Active → Prop}
    (test : TranslationExclusion T A (Row.tests w t h) (((u:ℝ)^12)⁻¹) (Row.precisionAt t))
    {f g : T.Point → ℝ} (hf : FiniteVec T f) (hg : FiniteVec T g)
    (nf : 0 ≤ f) (ng : 0 ≤ g) (bf : rootNorm T f ≤ 1) (bg : rootNorm T g ≤ 1)
    (ug : ∀ i, g i ≤ 1)
    (df : ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w (depth t) →
      rootNorm T (shift T (dilation x r) f-f) ≤ (depth t : ℝ)⁻¹)
    (dg : ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w (depth t) →
      rootNorm T (shift T (dilation (x+h) r) g-g) ≤ (depth t : ℝ)⁻¹) :
    mass T.wt (fun i => A i ∧ 1/8 ≤ f (row T T.core i) ∧ 1/8 ≤ g (row T T.core i)) ≤
      (u:ℝ)⁻¹ := by
  have ht : 100 ≤ t := by omega
  obtain ⟨he,he1,pay⟩ := count ht
  rw [tests_eq] at test
  have hv : (2048:ℝ) ≤ u := by exact_mod_cast hu
  have hs := small_error (show 100 ≤ u by omega) ut
  have hcost := cost ht
  have hrate := drift ht
  exact exclusion_at T (w := w) (h := h) (x := x) (a := limit t) (v := (u:ℝ))
    (e := error t) (η := Row.precisionAt t) (J := steps t)
    hv he he1 pay hs (row_rate ht) test hf hg nf ng bf bg ug
    (restrict_drift T hcost hrate df) (restrict_drift T hcost hrate dg)

#print axioms exclusion_at
#print axioms exclusion
end ConcreteF.TwoCenter
