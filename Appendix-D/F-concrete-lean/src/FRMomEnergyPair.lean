import FRMomEnergyTable
import FRPoleAffine

/-!
# Two rows in the normalized horizontal triangle

The same shifted subevent enters both energies. At each constant i the
factor independent of j is a unitary on all table points. At each j
there is an analogous factor independent of i. Both facts hold before
restricting the outputs to the expanded core.
-/

open scoped Classical BigOperators
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Final.PoleData ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

variable {k A : Type*} [Field k] [Fintype A] {q : A → ℝ} {w : k} {d e : ℕ}

theorem IsLaw.single_drop (pq : IsLaw q) (atom : ∀ a, q a ≤ 1/64)
    (P : A → Prop) (one : ∀ a b, P a → P b → a = b)
    {b : ℝ} (nn : 0 ≤ b) :
    63/64*b ≤ wgt q (fun a => if P a then 0 else b) := by
  have bound : mass q P ≤ 1/64 := by
    by_cases g : ∃ a, P a
    · obtain ⟨x,hx⟩ := g
      rw [mass,Finset.sum_eq_single_of_mem x (Finset.mem_univ _),flag_true hx,mul_one]
      · exact atom _
      intro j _ ne
      rw [flag_false (show ¬P j from fun hj => ne (one _ _ hj hx)),mul_zero]
    push Not at g
    simp [mass,g]
  have eq (a : A) : (if P a then 0 else b) = flag (¬P a) * b := by
    by_cases h : P a <;> simp [h]
  simp_rw [eq]
  rw [wgt_mul]
  apply mul_le_mul_of_nonneg_right _ nn
  exact (show 63/64 ≤ 1 - mass q P by linarith).trans_eq (pq.compl P).symm

theorem memberC {a : k} (ha : RatFunc.C a ∈ opSet w d) : member w d (RatFunc.C a) :=
  ⟨ha,0,a,by simp [lin]⟩

theorem memberX (w : k) (d : ℕ) : member w d RatFunc.X :=
  ⟨opSet_X _ _,1,0,by simp [lin]⟩

theorem pair_map (a b : k) (ab : a ≠ b) :
    affine a b ab = rowMap (-a) a (Units.mk0 (b-a) (sub_ne_zero.mpr ab.symm)) := by
  unfold affine rowMap
  congr 1
  apply Units.ext
  rfl

theorem pair_first (a b : k) (ab : a ≠ b) :
    affine a b ab =
      rowMap (-a) a 1 * rowOp 0 0 (Units.mk0 (b-a) (sub_ne_zero.mpr ab.symm)) := by
  simp [pair_map,rowOp,rowMap_mul]

theorem pair_second (a b : k) (ab : a ≠ b) :
    affine a b ab = rowMap (-b-1) (b+1) (-1) *
        rowOp (-1) 1 (Units.mk0 (a-b) (sub_ne_zero.mpr ab)) := by
  rw [pair_map,rowOp,rowMap_mul]
  congr 1
  · simp; ring
  · simp
  · apply Units.ext
    simp

variable (T : Table k)

def pairVec (a b : k) (f : T.Point → ℝ) : T.Point → ℝ :=
  if ab : a = b then 0 else shift T (affine a b ab) f

theorem pairVec_first (a b : k) (f : T.Point → ℝ) :
    pairVec T a b f = shift T (rowMap (-a) a 1) (dilate T 0 0 (b-a) f) := by
  by_cases ab : a = b
  · rw [pairVec,dif_pos ab,ab,sub_self,dilate_zero,shift_zero]
  rw [pairVec,dif_neg ab,pair_first,shift_mul,dilate,dif_neg (sub_ne_zero.mpr (Ne.symm ab))]

theorem pairVec_second (a b : k) (f : T.Point → ℝ) :
    pairVec T a b f = shift T (rowMap (-b-1) (b+1) (-1)) (dilate T (-1) 1 (a-b) f) := by
  by_cases ab : a = b
  · rw [pairVec,dif_pos ab,ab,sub_self,dilate_zero,shift_zero]
  rw [pairVec,dif_neg ab,pair_second,shift_mul,dilate,dif_neg (sub_ne_zero.mpr ab)]

theorem pairVec_nn (a b : k) (W : T.Active → Prop) (i : T.Point) :
    0 ≤ pairVec T a b (indicator T W) i := by
  rw [pairVec]
  split
  · exact le_rfl
  exact shift_indicator_nonneg _ _ _ _

theorem pairVec_active {W : T.Active → Prop} (named : Named T W 0 1 RatFunc.X)
    (a b : k) (i : T.Point) :
    pairVec T a b (indicator T W) i ≤ flag (tricolor
      (T.read i (RatFunc.C a)) (T.read i (RatFunc.C b)) (T.read i RatFunc.X)) := by
  rw [pairVec]
  split
  · exact flag_nn _
  next ab =>
    have h := shift_triangle T named (affine a b ab) i
    have h0 := affine_on_constants a b ab 0
    have h1 := affine_on_constants a b ab 1
    simp only [map_zero, map_one, mul_zero, mul_one, add_zero, add_sub_cancel] at h0 h1
    rwa [h0,h1,affine_X] at h

theorem pairVec_support {a b : k} (W : T.Active → Prop)
    (ha : RatFunc.C a ∈ opSet w e) (hb : RatFunc.C b ∈ opSet w e) (lim : e+3 ≤ d)
    (i : T.Point) (out : i.1 ∉ T.expand w d) :
    pairVec T a b (indicator T W) i = 0 := by
  rw [pairVec]
  split
  · rfl
  next ab =>
    exact shift_support T ((affine_small ab ha hb).mono lim) _ (indicator_support T W) i out

theorem pairVec_mass {a b : k} (W : T.Active → Prop)
    (ha : RatFunc.C a ∈ opSet w e) (hb : RatFunc.C b ∈ opSet w e) (lim : e+3 ≤ d) :
    wgt (T.W (T.expand w d)) (fun i =>
      pairVec T a b (indicator T W) (row T (T.expand w d) i)) =
        if a = b then 0 else mass T.wt W := by
  by_cases ab : a = b
  · simp [pairVec,ab,wgt]
  simp only [pairVec,dif_neg ab,if_neg ab]
  exact shifted_weight T ((affine_small ab ha hb).mono lim) W

theorem pairVec_energy (q : A → ℝ) (x : A → k) (f : T.Point → ℝ) :
    (wgt q fun i => sqNorm T (mix T q fun j => pairVec T (x i) (x j) f)) =
      pairEnergy T q x 0 0 f ∧
    (wgt q fun j => sqNorm T (mix T q fun i => pairVec T (x i) (x j) f)) =
      pairEnergy T q x (-1) 1 f := by
  constructor
  · simp only [pairVec_first,← shift_mix,sqNorm_shift,pairEnergy]
  · simp only [pairVec_second,← shift_mix,sqNorm_shift,pairEnergy]

theorem pairVec_total (pq : IsLaw q) (atom : ∀ a, q a ≤ 1/64)
    (x : A → k) (inj : Function.Injective x) (hx : ∀ i, RatFunc.C (x i) ∈ opSet w e)
    (lim : e+3 ≤ d) (W : T.Active → Prop) :
    63/64*mass T.wt W ≤ wgt (T.W (T.expand w d)) (fun i =>
      av2 q (fun a b => pairVec T (x a) (x b) (indicator T W) (row T (T.expand w d) i))) := by
  unfold av2
  rw [swap (T.W _) q]
  apply le_trans (b := wgt q (fun _ => 63/64*mass T.wt W))
  · rw [pq.const]
  apply wgt_mono pq.nn
  intro a
  rw [swap (T.W _) q]
  refine le_trans (pq.single_drop atom (fun b => x a = x b)
    (fun b c f g => inj (f.symm.trans g)) (mass_nn T.wt_nn W)) ?_
  exact le_of_eq (wgt_congr _ fun b => (pairVec_mass T W (hx a) (hx b) lim).symm)

#print axioms pairVec_energy
#print axioms pairVec_total
#print axioms pairVec_support

end ConcreteF.TriEnergy
