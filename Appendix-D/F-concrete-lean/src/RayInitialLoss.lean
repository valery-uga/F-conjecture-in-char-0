import RayInitialControl
import NetAccounting

/-! Losses from the low and high ends, and from imposing all the flatness
tests on one direction. All integrals use the unnormalized table mass. -/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
open ConcreteF.RayMatrix (Scale UnitBound Binary Flat)
noncomputable section
namespace ConcreteF.RayInitial
variable {J k : Type*} [Field k] [Fintype J]
    {μ : J → ℝ} {H R Q Z : Law k} {X : ℕ → Law k} {E : J → Prop}
    {f : J → k → ℝ} {δ η ω : ℝ} {a a' : k} {L : ℕ}

structure Losses (η δ ω : ℝ) (L : ℕ) : Prop where
  eta : 0 < η
  pos : 0 < δ
  nn : 0 ≤ ω
  fine : 16*ω ≤ η
  small : 20*δ^8 ≤ η^2
  tests : 5*((L:ℝ)+1)*δ^6 ≤ δ

theorem Losses.low (p : Losses η δ ω L) :
    2*(4*η+2*ω+η/8) + 2/η*(5*δ^8) ≤ 9*η := by
  apply le_of_mul_le_mul_left _ p.eta
  rw [mul_add η,← mul_assoc η (2/η),mul_div_cancel₀ _ p.eta.ne']
  nlinarith [p.small,mul_le_mul_of_nonneg_left p.fine p.eta.le]

theorem low_loss (p : Losses η δ ω L)
    (nn : ∀ j, 0 ≤ μ j) (size : mass μ E ≤ 2) (b : ∀ j, Binary (f j))
    (nz : a ≠ 0) (moves : Moves H R Q ω a) (control : AtOne μ H R Q E f δ) :
    mass (RayCount.joint μ H.p) (fun i => E i.1 ∧ low Q (f i.1) a η i.2.val) ≤ 9*η := by
  let c := (4*η+2*ω+η/8)
  have cp : 0 ≤ c := by unfold c; linarith [p.nn,p.eta]
  let D := fun j => H.avg (drift R Q (f j))
  have point (j : J) : flag (E j)*H.avg (fun h => flag (low Q (f j) a η h)) ≤
      flag (E j)*c + (2/η)*(flag (E j)*D j) := by
    refine (mul_le_mul_of_nonneg_left (low_hit p.eta p.nn (b j) nz moves)
      (flag_nn (E j))).trans_eq ?_
    dsimp only [D,c]
    ring
  have e := wgt_mono nn point
  rw [wgt_add,wgt_mul,mul_wgt] at e
  unfold mass
  simp only [flag_and]
  change wgt (RayCount.joint μ H.p) (fun i => flag (E i.1)*flag (low Q (f i.1) a η i.2.val)) ≤ _
  rw [joint_wgt μ H E (fun j h => flag (low Q (f j) a η h))]
  exact e.trans ((add_le_add (mul_le_mul_of_nonneg_right size cp)
    (mul_le_mul_of_nonneg_left control (div_nonneg (by norm_num) p.eta.le))).trans p.low)

structure Averages (μ : J → ℝ) (H R Q : Law k) (X : ℕ → Law k) (Z : Law k)
    (E : J → Prop) (f : J → k → ℝ) (L : ℕ) (δ : ℝ) : Prop where
  one : AtOne μ H R Q E f δ
  level : ∀ j < L, Control μ H R Q (X (j+1)) E f δ
  last : Control μ H R Q Z E f δ

def TestsPass (R Q : Law k) (X : ℕ → Law k) (Z : Law k)
    (f : k → ℝ) (L : ℕ) (δ : ℝ) (h : k) :=
  (∀ j < L, Flat (X (j+1)) R (fun x => f (h*x)) (profile Q f h) δ) ∧
    Flat Z R (fun x => f (h*x)) (profile Q f h) δ

theorem test_loss (p : Losses η δ ω L) (nn : ∀ j, 0 ≤ μ j)
    (h : Averages μ H R Q X Z E f L δ) :
    mass (RayCount.joint μ H.p) (fun i => E i.1 ∧
      ¬ TestsPass R Q X Z (f i.1) L δ i.2.val) ≤ δ := by
  let wt := RayCount.joint μ H.p
  have n := RayCount.joint_nn μ H.p nn H.law.nn
  let err := fun (j : Fin L) (i : J × ↥H.support) => E i.1 ∧
    ¬ Flat (X (j.val+1)) R (fun x => f i.1 (i.2.val*x)) (profile Q (f i.1) i.2.val) δ
  have s : mass wt (fun i => ∃ j, err j i) ≤ (L:ℝ)*(5*δ^6) := by
    apply (mass_exists_le _ n err).trans
    apply le_trans (Finset.sum_le_sum (g:=fun _ => 5*δ^6) (fun j _ =>
      (h.level _ j.isLt).fail nn p.pos))
    simp
  refine le_trans (mass_mono n ?_) ((mass_union_le n _ _).trans
    ((add_le_add s (h.last.fail nn p.pos)).trans (by linarith [p.tests])))
  rintro i ⟨e,t⟩
  by_cases l : ∀ j < L, Flat (X (j+1)) R (fun x => f i.1 (i.2.val*x))
      (profile Q (f i.1) i.2.val) δ
  · exact .inr ⟨e,fun z => t ⟨l,z⟩⟩
  push Not at l
  obtain ⟨j,hj,u⟩ := l
  exact .inl ⟨⟨j,hj⟩,e,u⟩

def Excellent (R Q : Law k) (X : ℕ → Law k) (Z : Law k)
    (f : k → ℝ) (L : ℕ) (δ η : ℝ) (h : k) :=
  (4*η ≤ profile Q f h ∧ profile Q f h ≤ 1-4*η) ∧ TestsPass R Q X Z f L δ h

theorem one_loss (p : Losses η δ ω L)
    (nn : ∀ j, 0 ≤ μ j) (size : mass μ E ≤ 2) (b : ∀ j, Binary (f j))
    (nz : a ≠ 0) (nz' : a' ≠ 0) (moves : Moves H R Q ω a) (moves' : Moves H R Q ω a')
    (h : Averages μ H R Q X Z E f L δ) :
    mass (RayCount.joint μ H.p) (fun i => E i.1 ∧
      f i.1 (i.2.val*a) = 1 ∧ f i.1 (i.2.val*a') = 0 ∧
      ¬ Excellent R Q X Z (f i.1) L δ η i.2.val) ≤ 18*η+δ := by
  have inv (j : J) : Binary (fun x => 1-f j x) := by
    intro x
    rcases b j x with h | h <;> simp [h]
  have s := low_loss p nn size b nz moves h.one
  have t := low_loss p nn size inv nz' moves' h.one.complement
  have n := RayCount.joint_nn μ H.p nn H.law.nn
  have v := (mass_union_le n _ _).trans (add_le_add s t)
  refine le_trans (mass_mono n ?_) ((mass_union_le n _ _).trans
    ((add_le_add v (test_loss p nn h)).trans (by linarith)))
  rintro i ⟨e,w,z,d⟩
  by_cases l : 4*η ≤ profile Q (f i.1) i.2.val
  · by_cases u : profile Q (f i.1) i.2.val ≤ 1-4*η
    · exact .inr ⟨e,fun a => d ⟨⟨l,u⟩,a⟩⟩
    · refine .inl (.inr ⟨e,by simp [z],?_⟩)
      simp only [profile,Law.avg_sub,Law.avg_const]
      unfold profile at u
      linarith
  · exact .inl (.inl ⟨e,w,le_of_not_ge l⟩)

#print axioms one_loss
end ConcreteF.RayInitial
