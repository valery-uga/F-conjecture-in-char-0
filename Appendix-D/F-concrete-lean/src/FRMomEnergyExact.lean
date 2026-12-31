import FRMomEnergyHorizontal

/-!
# The exact weighted triple identity on a single group slice

The original coloring equalities are needed only on the sampled constants
and the mark X. The diagonal terms with exactly two equal indices are
included in the identity.
-/

open scoped Classical BigOperators
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open RationalSections.Rooted (rgb)
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {k I A : Type*} [Field k] [Fintype I] [Fintype A]
    {S : Finset (RatFunc k)} {wt : I → ℝ} {χ : I → RatFunc k → Fin 4}

/-- This proof of the finite height input needs only a field. -/
private theorem height_nonzero {i j : k} (ne : i ≠ j) (a : RatFunc.C i ∈ S)
    (b : RatFunc.C j ∈ S) (c : RatFunc.X ∈ S) : height S ≠ 0 := by
  intro h
  obtain ⟨u,t⟩ := collinear a h
  obtain ⟨r,q⟩ := (same_run (base_runs _ u) (t _ b)
    (RatFunc.C_injective.ne ne) _).mp (t _ c)
  exact variable_varies ⟨i+r*(j-i),by rw [map_add,map_mul,map_sub]; exact q⟩

def constants (i j l : k) : Finset (RatFunc k) :=
  {RatFunc.C i,RatFunc.C j,RatFunc.C l,RatFunc.X}

theorem constants_height (i j l : k) :
    H (constants i j l) = if i = j ∧ i = l then 0 else 1 := by
  have h : height (constants i j l) ≤ 1 := by
    apply plane_le (o := 0) (one_ne_zero : (1 : RatFunc k) ≠ 0)
    intro u m
    refine ⟨u,?_,by simp⟩
    simp only [constants,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact ⟨0,i,by simp [lin]⟩
    · exact ⟨0,j,by simp [lin]⟩
    · exact ⟨0,l,by simp [lin]⟩
    exact ⟨1,0,by simp [lin]⟩
  split
  · rename_i e
    obtain ⟨rfl,rfl⟩ := e
    have q : height (constants i i i) = 0 := by
      apply vanishing (o := RatFunc.C i) (u := RatFunc.X-RatFunc.C i)
      intro u m
      simp [constants] at m
      rcases m with rfl|rfl
      · exact base_runs _ _
      exact last_runs _ _
    simp [H,q]
  next n =>
    have e : height (constants i j l) ≠ 0 := by
      by_cases p : i = j
      · exact height_nonzero (fun a => n ⟨p,a⟩)
          (by simp [constants]) (by simp [constants]) (by simp [constants])
      exact height_nonzero p (by simp [constants]) (by simp [constants]) (by simp [constants])
    simp [H,show height (constants i j l) = 1 by omega]

theorem flag_seen (c : RatFunc k → Fin 4) (t : Finset (RatFunc k)) :
    flag (seen t c) = (rgb (t.image c) : ℝ) := by
  have e : seen t c ↔ t.image c = {1,2,3} := by
    rw [seen_image, ← Finset.coe_image, ← Finset.coe_inj]
    simp only [Finset.coe_insert,Finset.coe_singleton]
  simp [flag,rgb,e]

theorem flag_tri (a b c : Fin 4) : flag (tricolor a b c) = (rgb {a,b,c} : ℝ) := by
  have e : tricolor a b c ↔ ({a,b,c} : Finset (Fin 4)) = {1,2,3} :=
    Localization.three_seen ![a,b,c]
  simp [flag,rgb,e]

def fullPair (c : RatFunc k → Fin 4) (a b : k) :=
  flag (tricolor (c (RatFunc.C a)) (c (RatFunc.C b)) (c RatFunc.X))

theorem fullPair_sym (c : RatFunc k → Fin 4) (a b : k) :
    fullPair c a b = fullPair c b a := by
  simp only [fullPair,flag_tri,Finset.insert_comm (c (RatFunc.C a))]

theorem fullPair_diag (c : RatFunc k → Fin 4) (a : k) :
    fullPair c a a = 0 := by
  rw [fullPair,flag_tri,Localization.twice_zero,Nat.cast_zero]

theorem fullPair_nn (c : RatFunc k → Fin 4) (a b : k) :
    0 ≤ fullPair c a b := flag_nn _

theorem base_weight (law : ArrayLaw S wt χ) (hz : (0 : RatFunc k) ∈ S)
    (ho : (1 : RatFunc k) ∈ S) (ht : RatFunc.X ∈ S) :
    mass wt (fun i => tricolor (χ i 0) (χ i 1) (χ i RatFunc.X)) = 1 := by
  have h := law (constants 0 1 1) (by
    simp only [constants,map_zero,map_one,Finset.insert_idem]
    exact Finset.insert_subset hz (Finset.insert_subset ho (Finset.singleton_subset_iff.mpr ht)))
  rw [constants_height,if_neg (by simp)] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  simp only [flag_tri,flag_seen,constants,map_zero,map_one,Finset.image_insert,
    Finset.image_singleton,Finset.insert_idem]

theorem pair_slice_triple (law : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    {a b c : k} (ha : RatFunc.C a ∈ S) (hb : RatFunc.C b ∈ S)
    (hc : RatFunc.C c ∈ S) (hx : RatFunc.X ∈ S) :
    wgt wt (fun i => fullPair (χ i) a b * fullPair (χ i) a c +
      fullPair (χ i) b a * fullPair (χ i) b c +
      fullPair (χ i) c a * fullPair (χ i) c b) =
      if a=b ∧ a=c then 0 else 1 := by
  have h := law {RatFunc.C a,RatFunc.C b,RatFunc.C c} (Finset.insert_subset ha
    (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc)))
  have z : H {RatFunc.C a,RatFunc.C b,RatFunc.C c} = 0 := by
    simpa using on_line 0 1 a b c
  rw [z,mass] at h
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hw i) (flag_nn _))).mp h
  rw [← constants_height, ← law (constants a b c) (Finset.insert_subset ha
    (Finset.insert_subset hb (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hx))))]
  apply Finset.sum_congr rfl
  intro i hi
  have u := he i hi
  rcases mul_eq_zero.mp u with h0|h0
  · rw [h0,zero_mul,zero_mul]
  rw [flag_seen] at h0
  simp only [Finset.image_insert, Finset.image_singleton,Nat.cast_eq_zero] at h0
  have e := congrArg (Nat.cast : ℕ → ℝ)
    (Localization.count_three _ _ _ (χ i RatFunc.X) h0)
  simp only [Nat.cast_add,Nat.cast_mul] at e
  simp only [fullPair,flag_tri,flag_seen,constants,Finset.image_insert,Finset.image_singleton,e]

theorem diagonal_av {q : A → ℝ} (pq : IsLaw q) :
    av q q q (fun a b c => if a=b ∧ a=c then 0 else 1) =
      1 - ∑ a, q a^3 := by
  have h (a b c : A) :
      (if a=b ∧ a=c then (0:ℝ) else 1) = 1 - flag (a=b) * flag (a=c) := by
    by_cases e : a=b
    · rw [flag_true e,one_mul]
      by_cases g : a = c
      · rw [if_pos ⟨e,g⟩, flag_true g, sub_self]
      · rw [if_neg (fun h => g h.2), flag_false g,sub_zero]
    rw [flag_false e,zero_mul,sub_zero,if_neg (fun h => e h.1)]
  have t (a : A) : wgt q (fun b => flag (a=b)) = q a := by
    simp [wgt,flag,mul_ite]
  have sub (f g : A → ℝ) : wgt q (fun i => f i - g i) = wgt q f - wgt q g := by
    simp only [wgt,mul_sub,Finset.sum_sub_distrib]
  simp only [av,h,sub,pq.const,mul_wgt,wgt_mul,t]
  congr 1
  unfold wgt
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem square_thirds (q : A → ℝ) (p : A → A → ℝ) :
    av q q q (fun a b c => p a b*p a c + p b a*p b c + p c a*p c b) =
      3 * axis2 q p := by
  let f := fun a b c => p a b*p a c
  have e1 : av q q q (fun a b c => p b a*p b c) = av q q q f := by
    exact swap q q (fun a b => wgt q (fun c => p b a*p b c))
  have e2 : av q q q (fun a b c => p c a*p c b) = av q q q f := by
    exact (av_rotate q q q f).symm
  have t : av q q q f = axis2 q p := by
    simp only [av,axis2,f,mul_wgt,wgt_mul,pow_two]
  have add (u v : A → A → A → ℝ) :
      av q q q (fun a b c => u a b c + v a b c) = av q q q u + av q q q v := by
    simp only [av,wgt_add]
  rw [add, add, e1, e2]
  change av q q q f + av q q q f + av q q q f = _
  rw [t]; ring

theorem pair_slice (law : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (hX : RatFunc.X ∈ S) {q : A → ℝ} (pq : IsLaw q) (x : A → k)
    (inj : Function.Injective x) (hx : ∀ a, RatFunc.C (x a) ∈ S) :
    wgt wt (fun i => axis2 q (fun a b => fullPair (χ i) (x a) (x b))) =
      (1 - ∑ a, q a^3) / 3 := by
  let p (i : I) (a b : A) := fullPair (χ i) (x a) (x b)
  let F (i : I) (a b c : A) := p i a b*p i a c + p i b a*p i b c + p i c a*p i c b
  have e (a b c : A) : wgt wt (fun i => F i a b c) =
      if a=b ∧ a=c then 0 else 1 := by
    have eq := pair_slice_triple law hw (hx a) (hx b) (hx c) hX
    simpa only [inj.eq_iff] using eq
  have eq := av_fubini wt q q q F
  simp only [e, diagonal_av pq] at eq
  have t (i : I) : av q q q (F i) = 3*axis2 q (p i) := square_thirds q (p i)
  simp only [t,mul_wgt] at eq
  exact (eq_div_iff (by norm_num : (3:ℝ) ≠ 0)).mpr ((mul_comm _ _).trans eq)

#print axioms pair_slice
#print axioms base_weight
end ConcreteF.TriEnergy
