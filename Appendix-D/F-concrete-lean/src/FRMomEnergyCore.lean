import FRMomEnergyExact

/-!
# The two-sided comparison for a horizontal pair

The full tricolor indicators bound the translated-core indicators
pointwise. On every row whose preimages lie on the core the two choices
agree. We therefore lose only a relative boundary factor, independently
of the number of constants and patterns.
-/

open scoped Classical BigOperators
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Final.PoleData ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

variable {k A : Type*} [Field k] [Fintype A] (T : Table k)
    {q : A → ℝ} {w : k} {d e : ℕ}

def baseEvent (i : T.Active) := tricolor
  (T.colors i 0) (T.colors i 1) (T.colors i RatFunc.X)

theorem baseEvent_named : Named T (baseEvent T) 0 1 RatFunc.X := fun _ h => h

theorem baseEvent_mass (test : T.tests w d) : mass T.wt (baseEvent T) = 1 :=
  base_weight (T.law test) (opSet_zero _ _) (opSet_one _ _) (opSet_X _ _)

theorem baseEvent_norm (test : T.tests w d) :
    sqNorm T (indicator T (baseEvent T)) = 1 :=
  (sqNorm_indicator T _).trans (baseEvent_mass T test)

theorem pairVec_safe (i : T.Point) (hi : i.1 ∈ T.safeIn w d)
    {a b : k} (ha : RatFunc.C a ∈ opSet w e) (hb : RatFunc.C b ∈ opSet w e)
    (lim : e+3 ≤ d) :
    pairVec T a b (indicator T (baseEvent T)) i = fullPair (T.read i) a b := by
  by_cases ab : a=b
  · rw [ab,fullPair_diag,pairVec,dif_pos rfl]; rfl
  have mem : (T.act (affine a b ab)⁻¹ i).1 ∈ T.core :=
    Table.safeIn_stays ((affine_small ab ha hb).mono lim) hi
  rw [pairVec,dif_neg ab,shift]
  let j : T.Active := (⟨_,mem⟩,(T.act (affine a b ab)⁻¹ i).2)
  rw [show indicator T (baseEvent T) (T.act (affine a b ab)⁻¹ i) =
        flag (baseEvent T j) from indicator_at T _ j]
  have hx (x : RatFunc k) : T.colors j x = T.read i (affine a b ab x) :=
    T.read_pull _ _ _
  have h0 := affine_on_constants a b ab 0
  have h1 := affine_on_constants a b ab 1
  simp only [map_zero, map_one, mul_zero, mul_one, add_zero, add_sub_cancel] at h0 h1
  rw [baseEvent,hx,hx,hx,h0,h1,affine_X,fullPair]

theorem rows_sum (U : Finset (Posn k)) (F : T.Point → ℝ) :
    wgt (T.W U) (fun i => F (row T U i)) =
      (∑ g ∈ U, wgt T.weights (fun i => F (g,i))) / T.core.card := by
  unfold wgt
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [← Finset.sum_attach U]
  simp only [row,Finset.sum_div,Table.W,Table.vol,div_mul_eq_mul_div,Finset.attach_eq_univ]

theorem safeIn_expand : T.safeIn w d ⊆ T.expand w d := by
  intro g hg
  exact Finset.mem_image₂.mpr ⟨1,mem_pool.mpr (small.one w d),g,Table.safeIn_subset hg,
    one_mul g⟩

theorem safeIn_fraction (bd : T.Boundary w d) (hd : 0 < d) :
    1 - 1 / (d:ℝ) ≤ (T.safeIn w d).card / (T.core.card : ℝ) := by
  have hcore : (0:ℝ) < T.core.card := by exact_mod_cast (Finset.card_pos.mpr T.nonempty)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have ne := bd.in_count
  rw [Finset.card_sdiff_of_subset Table.safeIn_subset] at ne
  have exactle : (d:ℝ) * ((T.core.card:ℝ) - (T.safeIn w d).card) ≤ T.core.card := by
    rw [← Nat.cast_sub (Finset.card_le_card Table.safeIn_subset),← Nat.cast_mul]
    exact_mod_cast ne
  field_simp
  linarith

theorem expand_fraction (he : d*(T.expand w d).card ≤ (d+1)*T.core.card)
    (hd : 0 < d) :
    (T.expand w d).card / (T.core.card : ℝ) ≤ 1 + 1 / (d:ℝ) := by
  have hcore : (0:ℝ) < T.core.card := by exact_mod_cast (Finset.card_pos.mpr T.nonempty)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have ef : (d:ℝ) * (T.expand w d).card ≤ ((d:ℝ)+1)*T.core.card := by exact_mod_cast he
  field_simp
  linarith

omit T in
theorem cube_error (pq : IsLaw q) {ε : ℝ} (atom : ∀ a, q a ≤ ε) :
    0 ≤ ∑ a, q a^3 ∧ ∑ a, q a^3 ≤ ε^2 := by
  refine ⟨Finset.sum_nonneg (fun a _ => pow_nonneg (pq.nn a) _),?_⟩
  refine le_trans ?_ (pq.const (ε^2)).le
  apply Finset.sum_le_sum
  intro a _
  rw [show q a^3 = q a * (q a)^2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pq.nn a) (atom a) 2) (pq.nn _)

theorem core_average (test : T.tests w d) (pq : IsLaw q)
    (x : A → k) (inj : Function.Injective x) (hx : ∀ a, RatFunc.C (x a) ∈ opSet w d)
    (F : A → A → T.Point → ℝ)
    (pos : ∀ a b i, 0 ≤ F a b i)
    (up : ∀ a b i, F a b i ≤ fullPair (T.read i) (x a) (x b))
    (safe : ∀ a b i, i.1 ∈ T.safeIn w d → F a b i = fullPair (T.read i) (x a) (x b)) :
    let E := wgt (T.W (T.expand w d)) (fun i => axis2 q (fun a b => F a b
        (row T (T.expand w d) i)))
    let val := (1 - ∑ a, q a^3)/3
    (T.safeIn w d).card / (T.core.card : ℝ) * val ≤ E ∧
      E ≤ (T.expand w d).card / (T.core.card : ℝ) * val := by
  let R := T.expand w d
  let V := T.safeIn w d
  let full := fun i : T.Point => axis2 q (fun a b => fullPair (T.read i) (x a) (x b))
  let act := fun i : T.Point => axis2 q (fun a b => F a b i)
  let val := (1 - ∑ a, q a^3)/3
  have hg (g : Posn k) (h : g ∈ R) :
      wgt T.weights (fun j => full (g,j)) = val :=
    pair_slice (test g h) T.nn (opSet_X _ _) pq x inj hx
  have hhi (i : T.Point) : act i ≤ full i := by
    exact wgt_mono pq.nn fun a => pow_le_pow_left₀
      (wgt_nn pq.nn (fun b => pos a b i)) (wgt_mono pq.nn fun b => up a b i) 2
  have hlow (g : Posn k) (h : g ∈ V) :
      wgt T.weights (fun j => act (g,j)) = val := by
    apply Eq.trans _ (hg g (safeIn_expand T h))
    apply wgt_congr
    intro j
    have hh (a b : A) := safe a b (g,j) h
    simp only [act,full,hh]
  change (V.card : ℝ) / T.core.card * val ≤ wgt (T.W R) (fun i => act (row T R i)) ∧
    wgt (T.W R) (fun i => act (row T R i)) ≤ (R.card : ℝ) / T.core.card * val
  rw [rows_sum T R act,div_mul_eq_mul_div,div_mul_eq_mul_div]
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have ss : (V.card:ℝ)*val = ∑ g ∈ V, wgt T.weights (fun j => act (g,j)) := by
      rw [Finset.sum_congr rfl hlow,Finset.sum_const,nsmul_eq_mul]
    rw [ss]
    exact Finset.sum_le_sum_of_subset_of_nonneg (safeIn_expand T) (fun _ _ _ =>
      wgt_nn T.nn (fun _ => wgt_nn pq.nn (fun _ => sq_nonneg _)))
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply le_trans (Finset.sum_le_sum (s := R) (fun g _ =>
      wgt_mono T.nn (fun j => hhi (g,j))))
    rw [Finset.sum_congr rfl hg,Finset.sum_const,nsmul_eq_mul]

#print axioms baseEvent_norm
#print axioms pairVec_safe
#print axioms core_average

end ConcreteF.TriEnergy
