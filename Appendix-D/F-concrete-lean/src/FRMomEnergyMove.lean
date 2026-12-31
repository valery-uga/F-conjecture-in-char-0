import FRMomEnergyTransport
import FRMomEnergyPair

/-! # Arithmetic depth and orbit identities for three rows -/

open scoped Classical BigOperators
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions
open ConcreteF.SecondChart (Good offset ratio pole sec Bdd offset_mem lin_mem)
noncomputable section
namespace ConcreteF.TriEnergy

variable {k A : Type*} [Field k] [Fintype A] {x y z : Pt k}
    {w a b c : k} {d e : ℕ} {q : A → ℝ}

private theorem up {X : RatFunc k} (h : X ∈ opSet w e) (l : e ≤ d) :
    X ∈ opSet w d := opSet_mono w l h

theorem vary_bdd (hx : Bdd w d x) (ha : RatFunc.C a ∈ opSet w d) :
    Bdd w d (vary x a) := ⟨hx.1,ha⟩

theorem sideM_mem (hy : Bdd w d y) (hz : Bdd w d z) :
    RatFunc.C (sideM y z) ∈ opSet w (d+2) := by
  rw [sideM,map_div₀,map_sub,map_sub]
  exact opSet_div (opSet_sub hz.2 hy.2) (opSet_sub hz.1 hy.1)

theorem sideC_mem (hy : Bdd w d y) (hz : Bdd w d z) :
    RatFunc.C (sideC y z) ∈ opSet w (d+4) := by
  rw [sideC,map_sub,map_mul]
  exact opSet_sub (up hy.2 (by omega)) (opSet_mul (sideM_mem hy hz) (up hy.1 (by omega)))

theorem triMap_small (h : Good x y z) (p : gap x y z a b c ≠ 0)
    (hx : Bdd w e x) (hy : Bdd w e y) (hz : Bdd w e z)
    (ha : RatFunc.C a ∈ opSet w e) (hb : RatFunc.C b ∈ opSet w e)
    (hc : RatFunc.C c ∈ opSet w e) :
    small w (e+8) (triMap h p) := by
  have t := vary_bdd hx ha
  have u := vary_bdd hy hb
  have v := vary_bdd hz hc
  have hr : RatFunc.C (multiplier h p:k) ∈ opSet w (e+5) := by
    rw [multiplier,Units.val_mk0,map_div₀]
    exact opSet_div (offset_mem t u v) (offset_mem hx hy hz)
  apply rowMap_small
  · rw [targetM,map_sub,map_mul]
    exact opSet_sub (up (sideM_mem u v) (by omega)) (opSet_mul hr (up (sideM_mem hy hz) (by omega)))
  · rw [targetC,map_sub,map_mul]
    exact opSet_sub (up (sideC_mem u v) (by omega)) (opSet_mul hr (up (sideC_mem hy hz) (by omega)))
  · exact up hr (by omega)

variable (T : Table k)

def triVec (h : Good x y z) (a b c : k) (f : T.Point → ℝ) : T.Point → ℝ :=
  if p : gap x y z a b c = 0 then 0 else shift T (triMap h p) f

theorem triVec_rotate (h : Good x y z) (a b c : k) (f : T.Point → ℝ) :
    triVec T h a b c f = triVec T (rotate_good h) b c a f := by
  by_cases h0 : gap x y z a b c = 0
  · rw [triVec,triVec,dif_pos h0,dif_pos ((gap_rotate h _ _ _).mp h0)]
  have h1 : gap y z x b c a ≠ 0 := mt (gap_rotate h _ _ _).mpr h0
  rw [triVec,triVec,dif_neg h0,dif_neg h1,triMap_rotate h h0 h1]

theorem triVec_factor (h : Good x y z) (a b c : k) (f : T.Point → ℝ) :
    triVec T h a b c f = shift T (pre h b c)
      (dilate T (sideM y z) (sideC y z) (a - pole x y z*b - ratio x y z*c) f) := by
  rw [← gap_formula]
  by_cases h0 : gap x y z a b c = 0
  · rw [triVec,dif_pos h0,h0,dilate_zero,shift_zero]
  rw [triVec,dif_neg h0,dilate,dif_neg h0,triMap_factor h h0,shift_mul]

theorem triVec_nn (h : Good x y z) (a b c : k) (W : T.Active → Prop) (i : T.Point) :
    0 ≤ triVec T h a b c (indicator T W) i := by
  rw [triVec]
  split
  · exact le_rfl
  exact shift_indicator_nonneg _ _ _ _

theorem triVec_correct (h : Good x y z) (a b c : k)
    {W : T.Active → Prop} (named : Named T W (sec x) (sec y) (sec z)) (i : T.Point) :
    triVec T h a b c (indicator T W) i ≤ flag (tricolor (T.read i (lin x.1 a))
      (T.read i (lin y.1 b)) (T.read i (lin z.1 c))) := by
  rw [triVec]
  split
  · exact flag_nn _
  next p =>
    have s := shift_triangle T named (triMap h p) i
    obtain ⟨u,v,t⟩ := triMap_goes h p
    rwa [u,v,t] at s

variable (h : Good x y z) (hx : Bdd w e x) (hy : Bdd w e y) (hz : Bdd w e z)
    (ha : RatFunc.C a ∈ opSet w e) (hb : RatFunc.C b ∈ opSet w e)
    (hc : RatFunc.C c ∈ opSet w e) (lim : e+8 ≤ d)

include hx hy hz ha hb hc lim in
theorem triVec_support (W : T.Active → Prop) (i : T.Point) (out : i.1 ∉ T.expand w d) :
    triVec T h a b c (indicator T W) i = 0 := by
  rw [triVec]
  split
  · rfl
  next p =>
    exact shift_support T ((triMap_small h p hx hy hz ha hb hc).mono lim) _
      (indicator_support T W) i out

include hx hy hz ha hb hc lim in
theorem triVec_mass (W : T.Active → Prop) :
    wgt (T.W (T.expand w d)) (fun i =>
      triVec T h a b c (indicator T W) (row T (T.expand w d) i)) =
        if gap x y z a b c = 0 then 0 else mass T.wt W := by
  by_cases p : gap x y z a b c = 0
  · simp [triVec,p,wgt]
  simp only [triVec,dif_neg p,if_neg p]
  exact shifted_weight T ((triMap_small h p hx hy hz ha hb hc).mono lim) _

include hx hy hz lim in
theorem triVec_total (pq : IsLaw q) (atom : ∀ i, q i ≤ 1/64)
    (u : A → k) (inj : Function.Injective u) (mem : ∀ i, RatFunc.C (u i) ∈ opSet w e)
    (W : T.Active → Prop) :
    63/64*mass T.wt W ≤ wgt (T.W (T.expand w d)) (fun i =>
      av q q q (fun a b c => triVec T h (u a) (u b) (u c) (indicator T W)
        (row T (T.expand w d) i))) := by
  rw [av_fubini,av_rotate,av]
  apply le_trans (b := wgt q (fun _ => 63/64*mass T.wt W))
  · rw [pq.const]
  apply wgt_mono pq.nn
  intro b
  apply le_trans (b := wgt q (fun _ => 63/64*mass T.wt W))
  · rw [pq.const]
  apply wgt_mono pq.nn
  intro c
  refine le_trans (pq.single_drop atom (fun a => gap x y z (u a) (u b) (u c) = 0)
    (fun a a' h₁ h₂ => inj (gap_unique _ _ _ _ _ h₁ h₂)) (mass_nn T.wt_nn W)) ?_
  exact le_of_eq (wgt_congr _ fun a => (triVec_mass T h hx hy hz
    (mem a) (mem b) (mem c) lim W).symm)

include hx hy hz lim in
theorem triVec_axis (q : A → ℝ) (u : A → k)
    (mem : ∀ i, RatFunc.C (u i) ∈ opSet w e) (W : T.Active → Prop) :
    wgt (T.W (T.expand w d)) (fun i => axis q q q (fun a b c =>
      triVec T h (u a) (u b) (u c) (indicator T W) (row T (T.expand w d) i))) =
    rowEnergy T q u (sideM y z) (sideC y z) (pole x y z) (ratio x y z)
      (indicator T W) := by
  have t := axis_weight T q (T.expand w d)
    (fun a b c => triVec T h (u a) (u b) (u c) (indicator T W))
    (fun a b c => triVec_support T h hx hy hz (mem a) (mem b) (mem c) lim W)
  rw [t]
  simp only [triVec_factor,← shift_mix,sqNorm_shift,rowEnergy]

#print axioms triMap_small
#print axioms triVec_rotate
#print axioms triVec_axis
#print axioms triVec_total
end ConcreteF.TriEnergy
