import FRMomEnergyPair

/-! # Testing one fixed center by a sampled subset of its line -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Confine

variable {A I : Type*} [Fintype A] [Fintype I]
    {q : A → ℝ} {N : ℕ}

def win (P Q : A → Prop) (f : Fin N → A) :=
  (∀ j, ¬ P (f j)) ∧ ∃ j, Q (f j)

theorem win_mass (pq : IsLaw q) {P Q : A → Prop} (dis : ∀ j, P j → ¬ Q j) (N : ℕ) :
    mass (sample q N) (win P Q) = (1-mass q P)^N - (1-mass q P-mass q Q)^N := by
  have c : mass q (fun j => ¬ P j ∧ ¬ Q j) = 1-mass q P-mass q Q := by
    rw [← pq.compl P]
    unfold mass
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases p : P j
    · simp [p,dis _ p]
    by_cases t : Q j <;> simp [p,t]
  have eq : mass (sample q N) (win P Q) =
      mass (sample q N) (fun f => ∀ j, ¬ P (f j)) -
      mass (sample q N) (fun f => ∀ j, ¬ P (f j) ∧ ¬ Q (f j)) := by
    unfold mass
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases a : ∀ j, ¬ P (f j)
    · by_cases b : ∃ j, Q (f j)
      · have t : ¬ (∀ j, ¬ P (f j) ∧ ¬ Q (f j)) := by
          obtain ⟨j,hj⟩ := b
          exact fun u => (u j).2 hj
        rw [flag_true (show win P Q f from ⟨a,b⟩),flag_true a,flag_false t]
        ring
      have t : ∀ j, ¬ P (f j) ∧ ¬ Q (f j) := fun j => ⟨a j,fun e => b ⟨j,e⟩⟩
      rw [flag_false (show ¬win P Q f from fun e => b e.2),flag_true a,flag_true t]
      ring
    have t : ¬ (∀ j, ¬ P (f j) ∧ ¬ Q (f j)) := fun b => a (fun j => (b j).1)
    rw [flag_false (show ¬win P Q f from fun e => a e.1),flag_false a,flag_false t]
    ring
  rw [eq,sample_all q (fun j => ¬ P j),sample_all q (fun j => ¬ P j ∧ ¬ Q j),pq.compl,c]

private theorem pow_gap (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ 1) (n : ℕ) :
    n*y*x^n ≤ (x+y)^n-x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ih hx,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg hx n) h1) hy,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) n) hy]

theorem win_lower (pq : IsLaw q) {P Q : A → Prop} (dis : ∀ j, P j → ¬ Q j)
    (low : 4*N*mass q P ≤ 1) (low' : 4*N*mass q Q ≤ 1) :
    N*mass q Q/2 ≤ mass (sample q N) (win P Q) := by
  have p := mass_nn pq.nn P
  have r := mass_nn pq.nn Q
  have both : 0 ≤ 1-mass q P-mass q Q := by
    have h := mass_mono pq.nn (P := Q) (Q := fun j => ¬ P j) (fun j qj pj => dis j pj qj)
    rw [pq.compl] at h
    linarith
  have lp := one_add_mul_le_pow (show (-2:ℝ) ≤ -mass q P-mass q Q by linarith) N
  rw [show 1+(-mass q P-mass q Q) = 1-mass q P-mass q Q by ring] at lp
  have hi : 1/2 ≤ (1-mass q P-mass q Q)^N := by linarith only [lp,low,low']
  have s := pow_gap _ _ both r (by linarith) N
  rw [sub_add_cancel] at s
  rw [win_mass pq dis]
  exact le_trans (by ring_nf; exact le_refl _ :
      (N:ℝ)*mass q Q/2 ≤ N*mass q Q*(1/2)) ((mul_le_mul_of_nonneg_left hi (by positivity)).trans s)

def left (z : A → A → ℝ) (a : A) := ∃ b, 0 < z a b

def trial (P Q : A → Prop) (z : A → A → ℝ) (a : A) (f : Fin N → A) :=
  left z a ∧ win P Q f

def trialAvg (N : ℕ) (q : A → ℝ) (P Q : A → Prop) (z : A → A → ℝ) :=
  wgt q (fun a => mass (sample q N) (trial P Q z a))

def fee (q : A → ℝ) (Q : A → Prop) (z : A → A → ℝ) :=
  wgt q (fun a => flag (left z a) * mass q Q)

def TrialBound (w : I → ℝ) (P Q : I → A → Prop) (Z : I → A → A → ℝ) :=
  ∀ (N : ℕ) (a : A) (f : Fin N → A),
    mass w (fun i => trial (P i) (Q i) (Z i) a f) ≤ 2

theorem trial_bound (w : I → ℝ) (pq : IsLaw q)
    {P Q : I → A → Prop} {Z : I → A → A → ℝ}
    (ok : TrialBound w P Q Z) (N : ℕ) :
    wgt w (fun i => trialAvg N q (P i) (Q i) (Z i)) ≤ 2 := by
  unfold trialAvg
  rw [swap w q]
  refine pq.le fun a => ?_
  change wgt w (fun i => wgt (sample q N) (fun f => flag (trial (P i) (Q i) (Z i) a f))) ≤ 2
  rw [swap w (sample q N)]
  exact (pq.iid N).le (fun f => ok N a f)

theorem fee_bound (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (pq : IsLaw q)
    {P Q : I → A → Prop} {Z : I → A → A → ℝ}
    (dis : ∀ i j, P i j → ¬ Q i j) (ok : TrialBound w P Q Z) :
    wgt w (fun i => fee q (Q i) (Z i)) ≤ 2 := by
  unfold fee
  rw [swap w q]
  refine pq.le fun a => ?_
  change wgt w (fun i => flag (left (Z i) a) * wgt q (fun b => flag (Q i b))) ≤ 2
  simp only [← mul_wgt]
  rw [swap w q]
  refine pq.le fun b => le_trans ?_ (ok 1 a (fun _ => b))
  refine wgt_mono hw (g := fun i => flag (trial (P i) (Q i) (Z i) a (fun _ : Fin 1 => b))) ?_
  intro i
  rw [← flag_and]
  exact flag_mono fun h => ⟨h.1,fun _ h' => dis _ _ h' h.2,⟨0,h.2⟩⟩

#print axioms win_lower
#print axioms trial_bound
end ConcreteF.Confine
