import StarsProfileSelect

/-!
# Testing a fixed label on a thickened frequency event

For a pair of events P,Q, suppose the a-neighborhood of P for the
sum of coordinate differences is contained in Q. The mass of P and
a specified color at a label is bounded by the integral on Q of that
color's row profile, plus an explicit loss. This allows sharp cutoffs,
avoiding a choice of the coefficients of any smoothing function.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.Compactness
noncomputable section
namespace ConcreteF.Row

variable {k H D : Type*} [Field k] [Fintype H] [Fintype D]

theorem distance_nn (u v : Pr H) : 0 ≤ distance u v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem thick_point {a : ℝ} (ha : 0 < a) {P Q : Pr H → Prop} (pq : thick a P Q)
    (u v : Pr H) (A : Prop) :
    flag (P u) * flag A ≤ flag (Q v) * flag A + a⁻¹ * distance u v := by
  have nn := mul_nonneg (inv_nonneg.mpr ha.le) (distance_nn u v)
  by_cases le : distance u v < a
  · exact (mul_le_mul_of_nonneg_right (flag_mono (fun h => pq u v h le)) (flag_nn _)).trans
      (le_add_of_nonneg_right nn)
  have full : 1 ≤ a⁻¹ * distance u v :=
    (inv_mul_cancel₀ ha.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (not_lt.mp le) (inv_nonneg.mpr ha.le))
  exact (mul_le_one₀ (flag_le _) (flag_nn _) (flag_le _)).trans
    (full.trans (le_add_of_nonneg_left (mul_nonneg (flag_nn _) (flag_nn _))))

variable (T : Table k) (U : Finset (Posn k)) (o v h : RatFunc k) (r : H → k) (p : Paint)
  (x : D → k) (q : D → ℝ)

def movedFreq (X : H → k → T.Rows U → Fin 4) (s : k) (b : T.Rows U) : Pr H :=
  fun i c => avgBit x X q i c s b

theorem stable_distance {X : H → k → T.Rows U → Fin 4} {μ : T.Rows U → ℝ}
    (nn : ∀ t, 0 ≤ μ t) (sub : ∑ t, μ t ≤ 1) {e : ℝ} (he : 0 < e)
    {C : Finset k} (stable : Stable T U X μ x q C e)
    (s : k) (hs : s ∈ C) :
    wgt μ (fun b => distance (movedFreq T U x q X s b) (freq (profile x X q) b))
      ≤ 20*(Fintype.card H:ℝ)*e := by
  let g (i : H) (c : Fin 4) (b : T.Rows U) :=
    |avgBit x X q i c s b - profile x X q i c b|
  have bound (i c) : wgt μ (g i c) ≤ 5*e :=
    subprob_L1 μ nn sub _ (by positivity) (stable i c s hs)
  change wgt μ (fun b => ∑ i, ∑ c, g i c b) ≤ _
  rw [wgt_sum μ (fun i b => ∑ c, g i c b)]
  refine (Finset.sum_le_sum (g := fun _ : H => 4*(5*e)) ?_).trans_eq ?_
  · intro i _
    rw [wgt_sum μ (g i)]
    refine (Finset.sum_le_sum (fun c _ => bound i c)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

def fixedTest (i : H) (c : Fin 4) (t : k) (P : Pr H → Prop) (b : T.Point) :=
  flag (P (freq (profile x (full T o v h r p) q) b)) *
    bit (full T o v h r p) i c t b

omit [Fintype H] in
theorem fixedTest_bound (i : H) (c : Fin 4) (t : k) (P : Pr H → Prop) (b : T.Point) :
    |fixedTest T o v h r p x q i c t P b| ≤ 1 := by
  rw [fixedTest,bit,abs_of_nonneg (mul_nonneg (flag_nn _) (flag_nn _))]
  exact mul_le_one₀ (flag_le _) (flag_nn _) (flag_le _)

omit [Fintype H] in
theorem fixedTest_shift (i : H) (c : Fin 4) (t : k) (P : Pr H → Prop) (s : k)
    (b : T.Rows U) :
    shift T (motion h s) (fixedTest T o v h r p x q i c t P) (row T U b) =
      flag (P (movedFreq T U x q (color T U o v h r p) s b)) *
        bit (color T U o v h r p) i c (s+t) b := by
  have hf : freq (profile x (full T o v h r p) q) (T.act (motion h s)⁻¹ (row T U b)) =
      movedFreq T U x q (color T U o v h r p) s b := by
    funext i c
    exact profile_shift T o v h r p x q i c s (row _ _ _)
  rw [shift,fixedTest,hf]
  exact congrArg (fun z => _ * z) (bit_shift T o v h r p i c s t (row T U b))

variable {f : T.Point → ℝ} {a e : ℝ}

theorem fixedTest_move (hf : ∀ i, i.1 ∉ U → f i = 0) (bf : rootNorm T f ≤ 1)
    (s : k) (dg : rootNorm T (shift T (motion h s) f - f) ≤ e)
    (V : T.Point → ℝ) (hV : ∀ b, |V b| ≤ 1) :
    wgt (density T U f) (fun b => V (row T U b)) ≤
      wgt (density T U f) (fun b => shift T (motion h s) V (row T U b)) + 2*e := by
  have le := (abs_le.mp (tv_drift T U hf bf (motion h s) dg V hV)).1
  simp only [wgt,mul_sub,Finset.sum_sub_distrib,← mul_assoc] at le
  simp only [wgt,density]
  linarith only [le]

/-- Loss incurred by testing against a frequency event enlarged by a. -/
def cmpLoss (n : ℕ) (a e : ℝ) := 20*(n:ℝ)*e/a + 2*e

theorem fixedTest_compare (hf : ∀ i, i.1 ∉ U → f i = 0) (bf : rootNorm T f ≤ 1)
    (he : 0 < e) (ha : 0 < a)
    {C : Finset k} (stable : Stable T U (color T U o v h r p) (density T U f) x q C e)
    (s : k) (hs : s ∈ C) (dg : rootNorm T (shift T (motion h s) f - f) ≤ e)
    (i : H) (c : Fin 4) (t : k) (P Q : Pr H → Prop) (pq : thick a P Q) :
    let X := color T U o v h r p
    let A := freq (profile x X q)
    wgt (density T U f) (fun b => flag (P (A b)) * bit X i c t b) ≤
      wgt (density T U f) (fun b => flag (Q (A b)) * bit X i c (s+t) b) +
        cmpLoss (Fintype.card H) a e := by
  intro X A
  let μ := density T U f
  let D0 := fun b => distance (movedFreq T U x q X s b) (A b)
  have hd : wgt μ D0 ≤ 20*(Fintype.card H:ℝ)*e :=
    stable_distance T U x q (density_nn T U f) (density_sub T U hf bf) he stable s hs
  have tv := fixedTest_move T U h hf bf s dg _ (fixedTest_bound T o v h r p x q i c t P)
  have eq : ∀ b, shift T (motion h s) (fixedTest T o v h r p x q i c t P) (row T U b) ≤
      flag (Q (A b)) * bit X i c (s+t) b + a⁻¹ * D0 b := by
    intro b
    rw [fixedTest_shift]
    exact thick_point ha pq _ _ _
  have up := wgt_mono (density_nn T U f) eq
  rw [wgt_add,mul_wgt] at up
  have bound := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr ha.le)
  refine (tv.trans (add_le_add up le_rfl)).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (add_le_add (bound.trans_eq (by rw [div_eq_inv_mul])) le_rfl)

theorem profile_comparison (hf : ∀ i, i.1 ∉ U → f i = 0) (bf : rootNorm T f ≤ 1)
    (hq : IsLaw q) (he : 0 < e) (ha : 0 < a)
    {C : Finset k} (stable : Stable T U (color T U o v h r p) (density T U f) x q C e)
    (F : Finset k) (sub : ∀ t ∈ F, ∀ d, x d - t ∈ C)
    (dg : ∀ s ∈ C, rootNorm T (shift T (motion h s) f - f) ≤ e) :
    Comparison (density T U f) (color T U o v h r p)
      (profile x (color T U o v h r p) q) F a (cmpLoss (Fintype.card H) a e) := by
  intro i c t ht P Q pq
  let μ := density T U f
  let X := color T U o v h r p
  let A := freq (profile x X q)
  let b := cmpLoss (Fintype.card H) a e
  have test (d : D) : wgt μ (fun t' => flag (P (A t')) * bit X i c t t') ≤
      wgt μ (fun t' => flag (Q (A t')) * bit X i c (x d) t') + b := by
    have same := sub _ ht d
    have w := fixedTest_compare T U o v h r p x q hf bf he ha stable (x d - t)
      same (dg _ same) i c t P Q pq
    simp only [sub_add_cancel] at w
    exact w
  have h₁ := wgt_mono hq.nn test
  rw [hq.const, wgt_add, hq.const, swap q μ] at h₁
  refine h₁.trans_eq (congrArg (fun z => z + b) ?_)
  apply wgt_congr
  intro b'
  rw [mul_wgt]
  simp only [profile,avgBit,zero_add]
  rfl

#print axioms stable_distance
#print axioms profile_comparison
end ConcreteF.Row
