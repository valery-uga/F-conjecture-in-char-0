import FRMomEnergyRare

/-!
# Triangle sampling. Energy along one coordinate

An ordered pair of colors is useful if some abundant color completes it
to a tricolored triple. This definition ignores the remaining coordinate.
For any useful pair, the conditional probability of a tricolored triple
is at least 1/N. Completing a square gives the degree bound.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
    {q : A → ℝ} {r : B → ℝ} {s : C → ℝ} {N M : ℕ}

def useful (q : A → ℝ) (N : ℕ) (f : A → Fin 4) (b c : Fin 4) :=
  ∃ a, 1/(N:ℝ) < freq q f a ∧ tricolor a b c

theorem useful_lower (pq : IsLaw q) (f : A → Fin 4) {b c : Fin 4}
    (ok : useful q N f b c) :
    1/(N:ℝ) ≤ mass q (fun a => tricolor (f a) b c) := by
  obtain ⟨d,r,hd⟩ := ok
  exact r.le.trans (mass_mono pq.nn (fun a eq => by rw [eq]; exact hd))

theorem not_useful_one (pq : IsLaw q) (f : A → Fin 4) (b c : Fin 4) :
    ¬useful q 1 f b c := by
  rintro ⟨d,lt,_⟩
  norm_num at lt
  exact lt.not_ge (pq.mass_le _)

/-- Average successes contributing an abundant first coordinate. -/
def high (q : A → ℝ) (r : B → ℝ) (s : C → ℝ) (N : ℕ)
    (f : A → Fin 4) (g : B → Fin 4) (k : C → Fin 4) (Z : A → B → C → ℝ) :=
  av q r s fun a b c => flag (useful q N f (g b) (k c)) * Z a b c

def trimean (q : A → ℝ) (r : B → ℝ) (s : C → ℝ)
    (f : A → Fin 4) (g : B → Fin 4) (k : C → Fin 4) :=
  av q r s fun a b c => flag (tricolor (f a) (g b) (k c))

def axis (q : A → ℝ) (r : B → ℝ) (s : C → ℝ) (Z : A → B → C → ℝ) :=
  wgt r fun b => wgt s fun c => (wgt q fun a => Z a b c)^2

theorem trimean_rotate (q : A → ℝ) (r : B → ℝ) (s : C → ℝ)
    (f : A → Fin 4) (g : B → Fin 4) (k : C → Fin 4) :
    trimean q r s f g k = trimean r s q g k f := by
  unfold trimean
  rw [av_rotate]
  simp_rw [tricolor_rotate (f _) (g _) (k _)]

private theorem high_degree (n : 0 < N) (pq : IsLaw q) (α : ℝ)
    (f : A → Fin 4) (b c : Fin 4) (z : A → ℝ) :
    24*α * wgt q (fun a => flag (useful q N f b c) * z a) ≤
      α^2 * mass q (fun a => tricolor (f a) b c) + 144*(N:ℝ) * (wgt q z)^2 := by
  rw [mul_wgt]
  have hn : (0:ℝ) < N := by exact_mod_cast n
  by_cases ok : useful q N f b c
  · rw [flag_true ok, one_mul]
    have h := (div_le_iff₀ hn).mp (useful_lower pq _ ok)
    apply le_of_mul_le_mul_right _ hn
    nlinarith only [sq_nonneg (α - (12:ℝ)*N*wgt q z), mul_le_mul_of_nonneg_left h (sq_nonneg α)]
  rw [flag_false ok,zero_mul,mul_zero]
  exact add_nonneg (mul_nonneg (sq_nonneg α) (mass_nn pq.nn _)) (by positivity)

theorem high_axis (n : 0 < N) (pq : IsLaw q) (pr : IsLaw r) (ps : IsLaw s) (α : ℝ)
    (f : A → Fin 4) (g : B → Fin 4) (k : C → Fin 4)
    (Z : A → B → C → ℝ) :
    24*α*high q r s N f g k Z ≤
      α^2*trimean q r s f g k + 144*(N:ℝ)*axis q r s Z := by
  unfold high trimean axis
  rw [av_rotate, av_rotate q r s]
  unfold av
  rw [← mul_wgt, ← mul_wgt, ← mul_wgt, ← wgt_add]
  apply wgt_mono pr.nn
  intro b
  rw [← mul_wgt, ← mul_wgt, ← mul_wgt, ← wgt_add]
  exact wgt_mono ps.nn fun c => high_degree n pq α f (g b) (k c) (fun a => Z a b c)

theorem high_one (pq : IsLaw q) (r : B → ℝ) (s : C → ℝ)
    (f : A → Fin 4) (g : B → Fin 4) (k : C → Fin 4)
    (Z : A → B → C → ℝ) :
    high q r s 1 f g k Z = 0 := by
  simp [high,av,not_useful_one pq,wgt]

theorem axis_sum (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pq : IsLaw q) (pr : IsLaw r) (ps : IsLaw s)
    (n : 0 < N) (α : ℝ)
    (f : I → A → Fin 4) (g : I → B → Fin 4) (k : I → C → Fin 4)
    (Z : I → A → B → C → ℝ)
    (cap : wgt w (fun i => trimean q r s (f i) (g i) (k i)) ≤ 2) :
    24*α*wgt w (fun i => high q r s N (f i) (g i) (k i) (Z i)) ≤
      α^2*2 + 144*(N:ℝ)*wgt w (fun i => axis q r s (Z i)) := by
  rw [← mul_wgt]
  refine le_trans (wgt_mono hw (fun i => high_axis n pq pr ps α (f i) (g i) (k i) (Z i))) ?_
  rw [wgt_add,mul_wgt,mul_wgt]
  exact add_le_add (mul_le_mul_of_nonneg_left cap (sq_nonneg _)) le_rfl

#print axioms axis_sum
#print axioms high_one

end ConcreteF.TriEnergy
