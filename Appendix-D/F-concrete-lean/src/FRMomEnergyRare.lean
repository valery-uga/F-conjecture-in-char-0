import FRMomEnergyLaw

/-!
# Rare-color estimate for two or three independently sampled rows

Take N samples on each of the first two rows and M on the last. With a
fixed outsider, M = 1. With three rows, M = N. This yields a common upper
bound for both cases, using only the all-active test on deterministic lists.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

def tricolor (a b c : Fin 4) :=
  (a=1 ∨ b=1 ∨ c=1) ∧ (a=2 ∨ b=2 ∨ c=2) ∧ (a=3 ∨ b=3 ∨ c=3)
instance (a b c : Fin 4) : Decidable (tricolor a b c) := by
  unfold tricolor
  infer_instance

abbrev Order := {p : Fin 4 × Fin 4 × Fin 4 // tricolor p.1 p.2.1 p.2.2}
theorem six_orders : Fintype.card Order = 6 := by decide +kernel

theorem tricolor_iff (a b c : Fin 4) : tricolor a b c ↔ allActive ![a,b,c] := by
  have e (v : Fin 4) : (∃ j, ![a,b,c] j = v) ↔ a = v ∨ b = v ∨ c = v := by
    constructor
    · rintro ⟨j,h⟩
      fin_cases j
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rintro (h|h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
  simp only [tricolor, allActive, e]

theorem tricolor_rotate (a b c : Fin 4) : tricolor a b c ↔ tricolor b c a := by
  unfold tricolor
  simp only [or_comm, or_left_comm]

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
    {q : A → ℝ} {r : B → ℝ} {s : C → ℝ} {N M : ℕ}

/-- A frequency at or below 1/N is called rare. The threshold is
measured separately in the law on each of the three rows. -/
def freq (q : A → ℝ) (f : A → Fin 4) (a : Fin 4) := mass q (fun x => f x = a)
def rare (N M : ℕ) (a b c : ℝ) :=
  a ≤ 1/(N:ℝ) ∧ b ≤ 1/(N:ℝ) ∧ c ≤ 1/(M:ℝ)

def cost (q : A → ℝ) (r : B → ℝ) (s : C → ℝ) (N M : ℕ)
    (f : A → Fin 4) (g : B → Fin 4) (k : C → Fin 4) (j : Order) : ℝ :=
  let a := freq q f j.val.1
  let b := freq r g j.val.2.1
  let c := freq s k j.val.2.2
  flag (rare N M a b c) * (a*b*c)

abbrev Samples (N M : ℕ) := Fin N ⊕ (Fin N ⊕ Fin M)

def sampleColors (f : A → Fin 4) (g : B → Fin 4) (k : C → Fin 4)
    (a : Fin N → A) (b : Fin N → B) (c : Fin M → C) : Samples N M → Fin 4 :=
  Sum.elim (f ∘ a) (Sum.elim (g ∘ b) (k ∘ c))

omit [Fintype A] [Fintype B] [Fintype C] in
theorem samples_active (f : A → Fin 4) (g : B → Fin 4) (k : C → Fin 4)
    (a : Fin N → A) (b : Fin N → B) (c : Fin M → C) (j : Order)
    (h1 : hit (fun x => f x = j.val.1) a)
    (h2 : hit (fun x => g x = j.val.2.1) b)
    (h3 : hit (fun x => k x = j.val.2.2) c) :
    allActive (sampleColors f g k a b c) := by
  obtain ⟨x,hx⟩ := h1
  obtain ⟨y,hy⟩ := h2
  obtain ⟨z,hz⟩ := h3
  have e (d : Fin 4) (hd : j.val.1 = d ∨ j.val.2.1 = d ∨ j.val.2.2 = d) :
      ∃ l, sampleColors f g k a b c l = d := by
    rcases hd with p|p|p
    · exact ⟨.inl x, hx.trans p⟩
    · exact ⟨.inr (.inl y), hy.trans p⟩
    · exact ⟨.inr (.inr z), hz.trans p⟩
  exact ⟨e _ j.property.1, e _ j.property.2.1, e _ j.property.2.2⟩

private theorem low_arith {a b c x y z n m : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hn : 0 ≤ n) (hm : 0 ≤ m)
    (p : n*a/2 ≤ x) (p' : n*b/2 ≤ y) (p'' : m*c/2 ≤ z) :
    a*b*c * (n^2*m) ≤ 8*(x*y*z) := by
  calc
    _ = 8 * ((n*a/2)*(n*b/2)*(m*c/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul p p' (by positivity) hx) p'' (by positivity) (by positivity))
      (by norm_num)

theorem rare_cost (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pq : IsLaw q) (pr : IsLaw r) (ps : IsLaw s)
    (f : I → A → Fin 4) (g : I → B → Fin 4) (k : I → C → Fin 4)
    (n : 0 < N) (m : 0 < M)
    (hs : ∀ (x : Fin N → A) (y : Fin N → B) (z : Fin M → C),
      mass w (fun i => allActive (sampleColors (f i) (g i) (k i) x y z)) ≤
        9*(N:ℝ)*(M:ℝ)) (j : Order) :
    wgt w (fun i => cost q r s N M (f i) (g i) (k i) j) ≤ 72/(N:ℝ) := by
  let P := fun i x => f i x = j.val.1
  let Q := fun i x => g i x = j.val.2.1
  let T := fun i x => k i x = j.val.2.2
  have good := success_cap w (pq.iid N) (pr.iid N) (ps.iid M)
    (fun i => hit (P i)) (fun i => hit (Q i)) (fun i => hit (T i))
    (b := 9 * (N:ℝ) * (M:ℝ))
    (fun x y z => le_trans (mass_mono hw fun i h =>
      samples_active _ _ _ _ _ _ _ h.1 h.2.1 h.2.2) (hs x y z))
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (N:ℝ)^2*(M:ℝ))
  have out : 72/(N:ℝ) * ((N:ℝ)^2*(M:ℝ)) = 8*(9*(N:ℝ)*(M:ℝ)) := by
    have hn : (0:ℝ) < N := Nat.cast_pos.mpr n
    field_simp
    ring
  rw [out]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left good (by norm_num : (0:ℝ) ≤ 8))
  rw [← wgt_mul, ← mul_wgt]
  apply wgt_mono hw
  intro i
  change flag (rare N M (mass q (P i)) (mass r (Q i)) (mass s (T i))) *
    (mass q (P i)*mass r (Q i)*mass s (T i)) * _ ≤ _
  by_cases ok : rare N M (mass q (P i)) (mass r (Q i)) (mass s (T i))
  · rw [flag_true ok, one_mul]
    exact low_arith (mass_nn pr.nn _) (mass_nn ps.nn _)
      (mass_nn (pq.iid N).nn _) (mass_nn (pr.iid N).nn _)
      (Nat.cast_nonneg N) (Nat.cast_nonneg M)
      (pq.hit_lower _ n ok.1) (pr.hit_lower _ n ok.2.1) (ps.hit_lower _ m ok.2.2)
  rw [flag_false ok,zero_mul,zero_mul]
  exact mul_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (mass_nn (pq.iid N).nn _) (mass_nn (pr.iid N).nn _))
      (mass_nn (ps.iid M).nn _))

#print axioms six_orders
#print axioms rare_cost

end ConcreteF.TriEnergy
