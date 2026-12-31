import ConfineEnergyChart

/-! # Transport of the subevent and both transverse exclusions -/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.TwoCenter
noncomputable section
namespace ConcreteF.Confine

variable {k A : Type*} [Field k] [Fintype A] (T : Table k)
    {x y z : RatFunc k} {w a b : k} {e d : ℕ} {p : Paint} {W : T.Active → Prop}

def vec (y z : RatFunc k) (a b : k) (f : T.Point → ℝ) :=
  if h : a=b then (0 : T.Point → ℝ) else shift T (chart y z a b h) f

def act (y : RatFunc k) (a : k) (f : T.Point → ℝ) :=
  if h : a=0 then (0 : T.Point → ℝ) else shift T (dilation y (Units.mk0 a h)) f

def energy (q : A → ℝ) (r : A → k) (y : RatFunc k) (f : T.Point → ℝ) :=
  wgt q fun i => sqNorm T (mix T q fun j => act T y (r j-r i) f)

theorem first (y z : RatFunc k) (a b : k) (f : T.Point → ℝ) :
    vec T y z a b f = shift T (translation (base y z a-y)) (act T y (b-a) f) := by
  by_cases h : a=b
  · rw [vec,dif_pos h,act,dif_pos (sub_eq_zero.mpr h.symm),shift_zero]
  rw [vec,dif_neg h,chart_left,act,dif_neg (sub_ne_zero.mpr (Ne.symm h)),shift_mul]

theorem second (y z : RatFunc k) (a b : k) (f : T.Point → ℝ) :
    vec T y z a b f = shift T (translation (base y z b-z) * dilation z (-1))
      (act T z (a-b) f) := by
  by_cases h : a=b
  · rw [vec,dif_pos h,act,dif_pos (sub_eq_zero.mpr h),shift_zero]
  rw [vec,dif_neg h,chart_right,act,dif_neg (sub_ne_zero.mpr h),shift_mul]

theorem energies (q : A → ℝ) (r : A → k) (y z : RatFunc k) (f : T.Point → ℝ) :
    (wgt q fun i => sqNorm T (mix T q fun j => vec T y z (r i) (r j) f)) =
        energy T q r y f ∧
    (wgt q fun j => sqNorm T (mix T q fun i => vec T y z (r i) (r j) f)) =
        energy T q r z f := by
  constructor
  · simp only [first,← shift_mix,sqNorm_shift,energy]
  · simp only [second,← shift_mix,sqNorm_shift,energy]

theorem support (hy : y ∈ opSet w e) (hz : z ∈ opSet w e)
    (ha : RatFunc.C a ∈ opSet w e) (hb : RatFunc.C b ∈ opSet w e) (lim : e+4 ≤ d)
    (W : T.Active → Prop) (i : T.Point) (out : i.1 ∉ T.expand w d) :
    vec T y z a b (indicator T W) i = 0 := by
  rw [vec]
  split
  · rfl
  next ab =>
    exact shift_support T ((chart_small hy hz ha hb ab).mono lim) _ (indicator_support T W) i out

theorem weight (hy : y ∈ opSet w e) (hz : z ∈ opSet w e)
    (ha : RatFunc.C a ∈ opSet w e) (hb : RatFunc.C b ∈ opSet w e) (lim : e+4 ≤ d)
    (W : T.Active → Prop) :
    wgt (T.W (T.expand w d)) (fun i =>
      vec T y z a b (indicator T W) (row T (T.expand w d) i)) =
        if a = b then 0 else mass T.wt W := by
  by_cases ab : a = b
  · simp [vec,ab,wgt]
  simp only [vec,dif_neg ab,if_neg ab]
  exact shifted_weight T ((chart_small hy hz ha hb ab).mono lim) W

theorem total {q : A → ℝ} (pq : IsLaw q) (atom : ∀ a, q a ≤ 1/64)
    (hy : y ∈ opSet w e) (hz : z ∈ opSet w e)
    (r : A → k) (inj : Function.Injective r) (hr : ∀ i, RatFunc.C (r i) ∈ opSet w e)
    (lim : e+4 ≤ d) (W : T.Active → Prop) :
    63/64*mass T.wt W ≤ wgt (T.W (T.expand w d)) (fun i =>
      av2 q (fun a b => vec T y z (r a) (r b) (indicator T W) (row T (T.expand w d) i))) := by
  unfold av2
  rw [swap (T.W _) q]
  apply le_trans (b := wgt q (fun _ => 63/64*mass T.wt W))
  · rw [pq.const]
  apply wgt_mono pq.nn
  intro a
  rw [swap (T.W _) q]
  refine le_trans (pq.single_drop atom (fun b => r a = r b)
    (fun b c f g => inj (f.symm.trans g)) (mass_nn T.wt_nn W)) ?_
  exact le_of_eq (wgt_congr _ fun b => (weight T hy hz (hr a) (hr b) lim W).symm)

theorem data (sub : ∀ i, W i → named T w e p x y z i)
    (ha : RatFunc.C a ∈ opSet w e) (hb : RatFunc.C b ∈ opSet w e) (i : T.Point)
    (pos : 0 < vec T y z a b (indicator T W) i) :
    let χ := p.val ∘ T.read i
    χ (base y z a) = 2 ∧ χ (base y z b) = 3 ∧ χ (tip x y z a b) = 1 ∧
    ∀ s : k, RatFunc.C s ∈ opSet w e →
      (χ (tip x y z a s) = 2 → tip x y z a s = base y z a) ∧
      (χ (tip x y z s b) = 3 → tip x y z s b = base y z b) := by
  intro χ
  by_cases h : a = b
  · simp [vec,h] at pos
  let g := chart y z a b h
  let t := T.act g⁻¹ i
  have hi : ∃ m : t.1 ∈ T.core, W (⟨t.1,m⟩,t.2) := by
    by_contra hn
    rw [vec,dif_neg h] at pos
    exact (lt_irrefl (0:ℝ)) (pos.trans_eq (flag_false hn))
  obtain ⟨m,hw⟩ := hi
  obtain ⟨cx,cy,cz,off⟩ := sub (⟨_,m⟩,t.2) hw
  have read (u : RatFunc k) : p.val (T.colors (⟨t.1,m⟩,t.2) u) = χ (chart y z a b h u) :=
    congrArg p.val (T.read_pull g i u)
  rw [read x,chart_apply] at cx
  rw [read y,chart_y] at cy
  rw [read z,chart_z] at cz
  refine ⟨cy,cz,cx,fun s hs => ⟨?_,?_⟩⟩
  · intro eq
    by_cases sa : s=a
    · simp [tip,sa]
    have t := (off _ (div_ne_zero (sub_ne_zero.mpr sa) (sub_ne_zero.mpr (Ne.symm h)))
      (ratio_mem ha hb hs)).1
    rw [read,pre_left] at t
    exact (t eq).elim
  · intro eq
    by_cases sb : s=b
    · simp [tip,sb]
    have t := (off _ (div_ne_zero (sub_ne_zero.mpr sb) (sub_ne_zero.mpr h))
      (ratio_mem hb ha hs)).2
    rw [read,pre_right] at t
    exact (t eq).elim

#print axioms data
#print axioms energies
end ConcreteF.Confine
