import StarsProfileDepth
import VecBasicTV

/-! # A single averaging law for every row, color and subsequent shift

The cost of the support of stage j is bounded by a depth common to all
choices of the frequencies. Only the almost-translation hypothesis on
the original function over this finite range is needed to select j.
-/
open scoped Classical BigOperators
open Function
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.LabelHeight RationalSections.Compactness
open ExplicitCurve (P E)

noncomputable section
namespace ConcreteF.Row

variable {k H D : Type*} [Field k] (T : Table k)
variable (U : Finset (Posn k)) (o v h : RatFunc k) (r : H → k) (p : Paint)

def full (i : H) (t : k) (b : T.Point) := p.val (T.read b (basePoint o v h (r i) t))

def color (i : H) (t : k) (b : T.Rows U) :=
  full T o v h r p i t (row T U b)

def density (f : T.Point → ℝ) (b : T.Rows U) := T.W U b * f (row T U b)^2

theorem density_nn (f : T.Point → ℝ) (b : T.Rows U) : 0 ≤ density T U f b :=
  mul_nonneg (T.W_nn _ _) (sq_nonneg _)

theorem density_sub {f : T.Point → ℝ} (support : ∀ i, i.1 ∉ U → f i = 0)
    (norm : rootNorm T f ≤ 1) : ∑ b, density T U f b ≤ 1 := by
  change wgt (T.W U) (fun i => f (i.1.val,i.2)^2) ≤ _
  rw [← sqNorm_rows T U _ support, ← rootNorm_sq]
  exact pow_le_one₀ (rootNorm_nn _ _) norm

theorem full_shift (i : H) (u t : k) (b : T.Point) :
    full T o v h r p i t (T.act (motion h u)⁻¹ b) = full T o v h r p i (u+t) b := by
  rw [full,T.read_pull,motion_at]
  rfl

theorem bit_shift (i : H) (c : Fin 4) (u t : k) (b : T.Point) :
    shift T (motion h u) (bit (full T o v h r p) i c t) b =
      bit (full T o v h r p) i c (u+t) b := by
  rw [shift,bit,full_shift]
  rfl

variable [Fintype D] (x : D → k) (q : D → ℝ)

theorem bit_mean (i : H) (c : Fin 4) :
    avgShift T q (fun d => motion h (x d)) (bit (full T o v h r p) i c 0) =
      profile x (full T o v h r p) q i c := by
  funext b
  unfold avgShift mix profile avgBit
  apply wgt_congr
  intro d
  simpa only [zero_add,add_zero] using bit_shift T o v h r p i c (x d) 0 b

theorem profile_shift (i : H) (c : Fin 4) (u : k) (b : T.Point) :
    shift T (motion h u) (profile x (full T o v h r p) q i c) b =
      avgBit x (full T o v h r p) q i c u b := by
  unfold shift profile avgBit
  apply wgt_congr
  intro d
  rw [zero_add]
  exact bit_shift T o v h r p i c u (x d) b

theorem restrict_rootNorm (f g : T.Point → ℝ) (hf : ∀ i, i.1 ∉ U → f i = 0) :
    wgt (density T U f) (fun b => g (row T U b)^2) = rootNorm T (f*g)^2 := by
  rw [rootNorm_sq, sqNorm_rows T U _ (fun i e => by rw [Pi.mul_apply,hf i e,zero_mul])]
  apply Finset.sum_congr rfl
  intro b _
  simp only [density, Pi.mul_apply, mul_pow, mul_assoc, row]

def Stable (X : H → k → T.Rows U → Fin 4) (μ : T.Rows U → ℝ)
    (x : D → k) (q : D → ℝ) (C : Finset k) (e : ℝ) : Prop :=
  ∀ i c t, t ∈ C → wgt μ (fun b =>
    (avgBit x X q i c t b - profile x X q i c b)^2) ≤ (5*e)^2

variable {f : T.Point → ℝ} {e : ℝ}

theorem stable_one (hf : ∀ i, i.1 ∉ U → f i = 0)
    (hq : IsLaw q) (i : H) (c : Fin 4) (t : k)
    (d : ∀ a, rootNorm T (shift T (motion h (x a)) f - f) ≤ e)
    (dg : rootNorm T (shift T (motion h t) f - f) ≤ e)
    (db : let b := avgShift T q (fun a => motion h (x a))
                   (f * bit (full T o v h r p) i c 0)
          rootNorm T (shift T (motion h t) b - b) ≤ 2 * e) :
    wgt (density T U f) (fun b =>
      (avgBit x (color T U o v h r p) q i c t b -
       profile x (color T U o v h r p) q i c b)^2) ≤ (5*e)^2 := by
  have le := profile_bound T hq (fun a => motion h (x a))
    (finiteVec_of_rows T U f hf) (bit (full T o v h r p) i c 0)
    (fun a => by rw [bit,abs_of_nonneg (flag_nn _)]; exact flag_le _) (motion h t) d dg db
  rw [bit_mean] at le
  refine le_trans ?_ (pow_le_pow_left₀ (rootNorm_nn T _) le 2)
  rw [← restrict_rootNorm T U _ _ hf]
  apply le_of_eq
  apply wgt_congr
  intro b
  rw [Pi.sub_apply, profile_shift]
  rfl

variable [Fintype H]

def testFamily (f : T.Point → ℝ) (q : H × Fin 4) :=
  f * bit (full T o v h r p) q.1 q.2 0

theorem family_small (sf : FiniteVec T f) (norm : rootNorm T f ≤ 1) :
    familySq T (fun _ => 1) (testFamily T o v h r p f) ≤ 4*Fintype.card H := by
  have bound (i : H × Fin 4) : sqNorm T (testFamily T o v h r p f i) ≤ 1 := by
    have le : rootNorm T (testFamily T o v h r p f i) ≤ 1 :=
      (rootNorm_mul_bound T sf
        (g := bit (full T o v h r p) i.1 i.2 0)
        (fun a => by rw [bit,abs_of_nonneg (flag_nn _)]; exact flag_le _)).trans norm
    rw [← rootNorm_sq]
    exact pow_le_one₀ (rootNorm_nn _ _) le
  simp only [familySq,wgt,one_mul]
  refine (Finset.sum_le_sum (fun i _ => bound i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

def Drift (f : T.Point → ℝ) (w : k) (m : ℕ) (e : ℝ) : Prop :=
  ∀ t : k, RatFunc.C t ∈ opSet w m → rootNorm T (shift T (motion h t) f - f) ≤ e

theorem select (hf : ∀ i, i.1 ∉ U → f i = 0) (norm : rootNorm T f ≤ 1)
    {w : k} {s J : ℕ} (hs : 100 ≤ s) (hJ : 0 < J)
    (hj : J ≤ s) (he : 0 < e) (steps : 4*(Fintype.card H:ℝ) ≤ (J:ℝ) * e^2)
    (drift : Drift T h f w (E s) e) :
    ∃ m : ℕ, s ≤ m ∧ P m ≤ E s ∧
      ∃ q : ↥(scalars w m) → ℝ, IsLaw q ∧
        Stable T U (color T U o v h r p) (density T U f) Subtype.val q (scalars w (P m)) e := by
  have sf := finiteVec_of_rows T U f hf
  let F := testFamily T o v h r p f
  have fin (i) : FiniteVec T (F i) := sf.mul_right _
  obtain ⟨j,lt,q,hq,small⟩ := joint_stopping T (fun _ => 1) (fun _ => zero_le_one)
    F fin (stage w s) (allowed w s h) (motion h) hJ (fun n _ => stages_nonempty _ _ _)
    (fun n _ => stages_le _ _ _) (fun n _ => stages_requested _ _ _ _)
    he ((family_small T o v h r p sf norm).trans steps)
  let m := grade s j
  have lim : P m ≤ E s := grade_limit hs (lt.trans_le hj)
  refine ⟨m,grade_start s j,lim,q,hq,?_⟩
  intro i c t ht
  have qi (a : ↥(stage w s j)) : rootNorm T (shift T (motion h a.val) f - f) ≤ e :=
    drift _ (opSet_mono w ((P.grows m).trans lim) (scalar_iff.mp a.property))
  have gt := drift t (opSet_mono w lim (scalar_iff.mp ht))
  apply stable_one T U o v h r p Subtype.val q hf hq i c t qi gt
  have tt := small (motion h t) (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
  exact (rootNorm_le_familyNorm T _ (i,c)).trans tt

#print axioms stable_one
#print axioms select
end ConcreteF.Row
