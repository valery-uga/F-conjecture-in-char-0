import FRMomEnergyLaw

/-!
# Sampling independent translations along one affine line

For each ordered pair of different rows i, j, include an independent
offset times the affine function equal to 1 at i and 0 at j. To test
a pair, one can freeze all offsets except (i,j) and (j,i). The two
remaining sampled labels are independent translates of their respective
profile averages. Every actual sample is on one and the same line.
-/

open scoped Classical BigOperators
open Finset Function
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Row

variable {B H D A k : Type*} [Field k]
  [Fintype B] [Fintype H] [Fintype D] [Fintype A]

theorem avg_diff_abs (q : A → ℝ) (hq : IsLaw q) (f : A → ℝ) (a : ℝ) :
    |wgt q f - a| ≤ wgt q (fun s => |f s - a|) := by
  have e : wgt q f - a = ∑ s, q s * (f s - a) := by
    simp only [wgt,mul_sub,sum_sub_distrib, ← sum_mul,hq.total,one_mul]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  apply sum_congr rfl
  intro s _
  rw [abs_mul,abs_of_nonneg (hq.nn s)]

theorem avg_L1 (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b)
    (q : A → ℝ) (hq : IsLaw q) (f : A → B → ℝ) (g : B → ℝ)
    {e : ℝ} (hb : ∀ s, wgt μ (fun b => |f s b - g b|) ≤ e) :
    wgt μ (fun b => |wgt q (fun s => f s b) - g b|) ≤ e := by
  refine (wgt_mono hμ fun b => avg_diff_abs q hq (fun s => f s b) (g b)).trans ?_
  rw [swap μ q]
  exact hq.le hb

theorem wgt_diff_abs (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (f g : B → ℝ) :
    |wgt μ f - wgt μ g| ≤ wgt μ (fun b => |f b - g b|) := by
  have e : wgt μ f - wgt μ g = ∑ b, μ b * (f b - g b) := by
    simp only [wgt,mul_sub,sum_sub_distrib]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  apply sum_congr rfl
  intro b _
  rw [abs_mul,abs_of_nonneg (hμ b)]

theorem subprob_L1 (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b)
    (sub : ∑ b, μ b ≤ 1) (f : B → ℝ) {e : ℝ} (he : 0 < e)
    (bound : wgt μ (fun b => (f b)^2) ≤ e^2) :
    wgt μ (fun b => |f b|) ≤ e := by
  have t : 2*e * wgt μ (fun b => |f b|) ≤
      wgt μ (fun b => (f b)^2) + (∑ b, μ b) * e^2 := by
    rw [← mul_wgt, sum_mul]
    unfold wgt
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro b _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hμ b)
    nlinarith [sq_nonneg (|f b|-e),sq_abs (f b)]
  have up := mul_le_of_le_one_left (sq_nonneg e) sub
  exact le_of_mul_le_mul_left (by linarith only [t,up,bound] :
    2*e * wgt μ (fun b => |f b|) ≤ 2*e * e) (by positivity)

theorem abs_mul_sub_le {a b c d : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) 1) : |a*b-c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b-c*d = (a-c)*d+a*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hd.1,abs_of_nonneg ha.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd.2)
    (mul_le_of_le_one_left (abs_nonneg _) ha.2)

theorem pair_L1 (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b)
    {u v p r : B → ℝ} {e e' : ℝ}
    (hu : ∀ b, u b ∈ Set.Icc (0:ℝ) 1) (hr : ∀ b, r b ∈ Set.Icc (0:ℝ) 1)
    (hp : wgt μ (fun b => |u b - p b|) ≤ e) (hq : wgt μ (fun b => |v b - r b|) ≤ e') :
    wgt μ (fun b => |u b * v b - p b * r b|) ≤ e+e' := by
  refine (wgt_mono hμ (fun b => abs_mul_sub_le (b := v b) (c := p b) (hu b) (hr b))).trans ?_
  rw [wgt_add]
  exact add_le_add hp hq

def iid (A : Type*) [Fintype A] (q : D → ℝ) (u : A → D) : ℝ := ∏ i, q (u i)

theorem iid_law (A : Type*) [Fintype A] [DecidableEq A] {q : D → ℝ} (hq : IsLaw q) : IsLaw (iid A q) := by
  constructor
  · intro u
    exact prod_nonneg fun _ _ => hq.nn _
  rw [show (∑ u, iid A q u) = ∏ _ : A, ∑ s, q s from
    (Fintype.prod_sum (κ := fun _ : A => D) (fun _ s => q s)).symm]
  simp [hq.total]

variable [DecidableEq A]

omit [Fintype D] in
theorem iid_change (a : A) (q : D → ℝ) (u : A → D) (s : D) :
    iid A q (update u a s) * q (u a) = iid A q u * q s := by
  unfold iid
  rw [← mul_prod_erase _ _ (mem_univ a), ← mul_prod_erase _ (fun i => q (u i)) (mem_univ a),
    update_self]
  have eq : (∏ i ∈ univ.erase a, q (update u a s i)) =
      ∏ i ∈ univ.erase a, q (u i) :=
    prod_congr rfl fun _ h => by rw [update_of_ne (mem_erase.mp h).1]
  rw [eq]
  ring

theorem iid_replace {q : D → ℝ} (hq : IsLaw q) (a : A) (F : (A → D) → ℝ) :
    wgt (iid A q) F = wgt (iid A q) (fun u => wgt q (fun s => F (update u a s))) := by
  let flip := fun z : (A → D) × D => (update z.1 a z.2,z.1 a)
  have inv : Involutive flip := by rintro ⟨u,s⟩; simp [flip]
  let equiv : Equiv.Perm ((A → D) × D) := ⟨flip,flip,inv,inv⟩
  calc
    _ = ∑ u : A → D, ∑ s, iid A q u * (q s * F u) := by
      apply sum_congr rfl
      intro u _
      rw [← mul_sum, ← sum_mul,hq.total,one_mul]
    _ = ∑ u : A → D, ∑ s, iid A q u * (q s * F (update u a s)) := by
      rw [← Fintype.sum_prod_type' (fun u s => iid A q u * (q s * F u)),
          ← Fintype.sum_prod_type' (fun u s => iid A q u * (q s * F (update u a s)))]
      symm
      apply Fintype.sum_equiv equiv
      rintro ⟨u,s⟩
      change iid A q u * (q s * F (update u a s)) =
        iid A q (update u a s) * (q (u a) * F (update u a s))
      rw [← mul_assoc,← mul_assoc,iid_change]
    _ = _ := by simp only [wgt,mul_sum]

theorem iid_replace_two {q : D → ℝ} (hq : IsLaw q) (a b : A) (F : (A → D) → ℝ) :
    wgt (iid A q) F =
      wgt (iid A q) (fun u => wgt q (fun s => wgt q (fun t => F (update (update u a s) b t)))) := by
  rw [iid_replace hq b F]
  exact iid_replace hq a (fun u => wgt q (fun t => F (update u b t)))

abbrev Config (H D : Type*) := (H × H) → D

def coeff (r : H → k) (i : H) (a : H × H) := (r i - r a.2)/(r a.1-r a.2)

def line (r : H → k) (x : D → k) (i : H) (u : Config H D) : k :=
  ∑ a, coeff r i a * x (u a)

def rest (r : H → k) (x : D → k) (i j : H) (u : Config H D) :=
  ∑ a ∈ univ.erase (i,j), coeff r i a * x (u a)

omit [Fintype D] in
theorem line_replace {r : H → k} (hr : Injective r) (x : D → k)
    {i j : H} (ne : i ≠ j) (u : Config H D) (d : D) :
    line r x i (update u (i,j) d) = rest r x i j u + x d := by
  unfold line rest
  rw [← add_sum_erase _ _ (mem_univ (i,j)), update_self]
  rw [show coeff r i (i,j) = 1 from div_self (sub_ne_zero.mpr (hr.ne ne)),one_mul,add_comm]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [update_of_ne (mem_erase.mp ha).1]

omit [Fintype D] in
theorem line_ignores (r : H → k) (x : D → k) (i j : H) (u : Config H D) (d : D) :
    line r x i (update u (j,i) d) = line r x i u := by
  apply sum_congr rfl
  intro a _
  by_cases h : a = (j,i)
  · subst a
    simp [coeff]
  rw [update_of_ne h]

omit [Fintype D] in
theorem line_affine (r : H → k) (x : D → k) (u : Config H D) :
    ∃ b m : k, ∀ i, line r x i u = b + r i * m := by
  refine ⟨∑ a : H × H, (-r a.2)/(r a.1-r a.2)*x (u a),
    ∑ a : H × H, 1/(r a.1-r a.2)*x (u a),?_⟩
  intro i
  unfold line
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  unfold coeff
  ring

#print axioms iid_replace_two
#print axioms line_affine
end ConcreteF.Row
