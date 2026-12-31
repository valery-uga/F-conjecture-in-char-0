import FluctuationRamp

/-!
# The line test and the three anchor profiles

For three prescribed active colors on a single line at least one
empirical frequency must vanish. The same estimate permits two of the
anchors to be equal. Together with the matrix of quartets and the
one-point tests this gives the exceptional mass 11a in Note P.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
open Finset
noncomputable section
namespace ConcreteF.Fluct

variable {B : Type*} [Fintype B] (μ : B → ℝ)
  (hμ : ∀ b, 0 ≤ μ b) (sub : ∑ b, μ b ≤ 1)

include hμ in
theorem cover_two {A Y Z : B → Prop} {s t : ℝ} (h : ∀ b, 0 < μ b → A b → Y b ∨ Z b)
    (hy : mass μ Y ≤ s) (hz : mass μ Z ≤ t) :
    mass μ A ≤ s+t := by
  refine le_trans ?_ ((mass_union_le hμ Y Z).trans (add_le_add hy hz))
  refine Finset.sum_le_sum fun b _ => ?_
  rcases (hμ b).eq_or_lt with e|p
  · rw [← e,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (flag_mono (h b p)) p.le

include hμ in
theorem cover_three {A X Y Z : B → Prop} {r s t : ℝ}
    (h : ∀ b, 0 < μ b → A b → X b ∨ Y b ∨ Z b)
    (hx : mass μ X ≤ r) (hy : mass μ Y ≤ s) (hz : mass μ Z ≤ t) :
    mass μ A ≤ r+(s+t) :=
  cover_two μ hμ h hx ((mass_union_le hμ Y Z).trans (add_le_add hy hz))

include hμ in
theorem empirical_zero {P X : B → ℝ} {a l : ℝ} (ha : 0 < a)
    (h : wgt μ (fun b => (X b-P b)^2) ≤ l^2) :
    mass μ (fun b => a ≤ P b ∧ X b = 0) ≤ l^2/a^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ha)]
  change wgt μ (fun b => flag (a ≤ P b ∧ X b = 0)) * a^2 ≤ _
  rw [← wgt_mul]
  refine (wgt_mono hμ ?_).trans h
  intro b
  by_cases e : a ≤ P b ∧ X b = 0
  · rw [flag_true e,one_mul,e.2,zero_sub,neg_sq]
    exact pow_le_pow_left₀ ha.le e.1 2
  rw [flag_false e,zero_mul]
  exact sq_nonneg _

def collide (a : ℝ) (P Q U : B → ℝ) (b : B) := a ≤ P b ∧ a ≤ Q b ∧ a ≤ U b

include hμ in
theorem line_bound {P Q U X Y Z : B → ℝ} {a l : ℝ} (ha : 0 < a)
    (hx : wgt μ (fun b => (X b-P b)^2) ≤ l^2)
    (hy : wgt μ (fun b => (Y b-Q b)^2) ≤ l^2)
    (hz : wgt μ (fun b => (Z b-U b)^2) ≤ l^2)
    (absent : ∀ b, 0 < μ b → X b = 0 ∨ Y b = 0 ∨ Z b = 0) :
    mass μ (collide a P Q U) ≤ 3*l^2/a^2 := by
  have h := cover_three μ hμ (A := collide a P Q U)
    (fun b hb h => by
      rcases absent b hb with q|q|q
      · exact Or.inl ⟨h.1,q⟩
      · exact Or.inr (Or.inl ⟨h.2.1,q⟩)
      exact Or.inr (Or.inr ⟨h.2.2,q⟩))
    (empirical_zero μ hμ ha hx) (empirical_zero μ hμ ha hy) (empirical_zero μ hμ ha hz)
  exact h.trans_eq (by ring)

section
variable {K J : Type*} [Field K] [Fintype J]

def onLine (χ : B → RatFunc K → Fin 4) (y v : B → RatFunc K)
    (t : B → J → K) (q : J → ℝ) (c : Fin 4) (b : B) :=
  mass q fun j => χ b (y b + RatFunc.C (t b j) * v b) = c

omit [Fintype B] in
theorem onLine_zero (χ : B → RatFunc K → Fin 4) (y v : B → RatFunc K)
    (t : B → J → K) (q : J → ℝ) (c : Fin 4) (b : B)
    (h : onLine χ y v t q c b ≠ 0) :
    ∃ j, χ b (y b + RatFunc.C (t b j)*v b) = c := by
  by_contra! n
  exact h (sum_eq_zero fun j _ => by rw [flag_false (n j),mul_zero])

omit [Fintype B] in
theorem line_absent (χ : B → RatFunc K → Fin 4) (y v : B → RatFunc K)
    (t₁ t₂ t₃ : B → J → K) (q : J → ℝ) (b : B)
    (T : Finset (RatFunc K)) (h : LinesOn T (χ b))
    (l₁ : ∀ j, y b + RatFunc.C (t₁ b j)*v b ∈ T)
    (l₂ : ∀ j, y b + RatFunc.C (t₂ b j)*v b ∈ T)
    (l₃ : ∀ j, y b + RatFunc.C (t₃ b j)*v b ∈ T) :
    onLine χ y v t₁ q 1 b = 0 ∨ onLine χ y v t₂ q 2 b = 0 ∨ onLine χ y v t₃ q 3 b = 0 := by
  by_contra! m
  obtain ⟨i,a⟩ := onLine_zero _ _ _ _ _ _ _ m.1
  obtain ⟨j,c⟩ := onLine_zero _ _ _ _ _ _ _ m.2.1
  obtain ⟨l,d⟩ := onLine_zero _ _ _ _ _ _ _ m.2.2
  exact h _ _ _ _ _ (l₁ i) (l₂ j) (l₃ l) a c d
end

abbrev Freqs (B : Type*) := Fin 4 → B → ℝ
def Normal (p : Freqs B) := ∀ b, p 0 b + p 1 b + p 2 b + p 3 b = 1

def actual (X Y Z : B → Fin 4) (b : B) := X b = 1 ∧ Y b = 2 ∧ Z b = 3

def ClearColors (a : ℝ) (P Q U : Freqs B) (b : B) : Prop :=
  (P 2 b < a ∧ P 3 b < a) ∧ (Q 1 b < a ∧ Q 3 b < a) ∧
  (U 1 b < a ∧ U 2 b < a) ∧
  (1-3*a < P 1 b ∨ 1-3*a < Q 2 b ∨ 1-3*a < U 3 b)

/-- Consequences of six tests with a repeated anchor. -/
structure Repeated (a l : ℝ) (P Q U : Freqs B) : Prop where
  p₂ : mass μ (collide a (P 1) (P 2) (U 3)) ≤ 3*l^2/a^2
  p₃ : mass μ (collide a (P 1) (Q 2) (P 3)) ≤ 3*l^2/a^2
  q₁ : mass μ (collide a (Q 1) (Q 2) (U 3)) ≤ 3*l^2/a^2
  q₃ : mass μ (collide a (P 1) (Q 2) (Q 3)) ≤ 3*l^2/a^2
  u₁ : mass μ (collide a (U 1) (Q 2) (U 3)) ≤ 3*l^2/a^2
  u₂ : mass μ (collide a (P 1) (U 2) (U 3)) ≤ 3*l^2/a^2

include hμ in
theorem wrong_colors {a l : ℝ} {P Q U : Freqs B} (rep : Repeated μ a l P Q U) :
    mass μ (fun b => collide a (P 1) (Q 2) (U 3) b ∧
      ¬((P 2 b < a ∧ P 3 b < a) ∧ (Q 1 b < a ∧ Q 3 b < a) ∧
        (U 1 b < a ∧ U 2 b < a))) ≤ 18*l^2/a^2 := by
  let bad (V : Freqs B) i j b := collide a (P 1) (Q 2) (U 3) b ∧ ¬(V i b < a ∧ V j b < a)
  have x : mass μ (bad P 2 3) ≤ 3*l^2/a^2 + 3*l^2/a^2 := by
    refine cover_two _ hμ ?_ rep.p₂ rep.p₃
    rintro b _ ⟨⟨h1,h2,h3⟩,n⟩
    by_cases t : a ≤ P 2 b
    · exact Or.inl ⟨h1,t,h3⟩
    exact Or.inr ⟨h1,h2,le_of_not_gt (fun g => n ⟨lt_of_not_ge t,g⟩)⟩
  have y : mass μ (bad Q 1 3) ≤ 3*l^2/a^2 + 3*l^2/a^2 := by
    refine cover_two _ hμ ?_ rep.q₁ rep.q₃
    rintro b _ ⟨⟨h1,h2,h3⟩,n⟩
    by_cases t : a ≤ Q 1 b
    · exact Or.inl ⟨t,h2,h3⟩
    exact Or.inr ⟨h1,h2,le_of_not_gt (fun g => n ⟨lt_of_not_ge t,g⟩)⟩
  have z : mass μ (bad U 1 2) ≤ 3*l^2/a^2 + 3*l^2/a^2 := by
    refine cover_two _ hμ ?_ rep.u₁ rep.u₂
    rintro b _ ⟨⟨h1,h2,h3⟩,n⟩
    by_cases t : a ≤ U 1 b
    · exact Or.inl ⟨t,h2,h3⟩
    exact Or.inr ⟨h1,le_of_not_gt (fun g => n ⟨lt_of_not_ge t,g⟩),h3⟩
  refine le_trans (cover_three _ hμ ?_ x y z) (by exact le_of_eq (by ring))
  rintro b _ ⟨t,n⟩
  unfold bad
  tauto

include hμ sub in
theorem clean_estimate {a l : ℝ} (ha : 0 < a) (hl : 18*l^2/a^2 ≤ a)
    {X Y Z : B → Fin 4} {P Q U : Freqs B}
    (hp : Normal P) (hq : Normal Q) (hu : Normal U)
    (hx : Compare μ (P 1) (fun b => X b = 1) a)
    (hy : Compare μ (Q 2) (fun b => Y b = 2) a)
    (hz : Compare μ (U 3) (fun b => Z b = 3) a)
    (rep : Repeated μ a l P Q U) (sm : mass μ (six P Q U a) ≤ a) :
    mass μ (fun b => actual X Y Z b ∧ ¬ClearColors a P Q U b) ≤ 11*a := by
  have low : mass μ (fun b => actual X Y Z b ∧ ¬collide a (P 1) (Q 2) (U 3) b) ≤ 9*a := by
    refine le_trans (cover_three _ hμ ?_ (low_occurrence _ hμ sub ha ha.le hx)
      (low_occurrence _ hμ sub ha ha.le hy) (low_occurrence _ hμ sub ha ha.le hz))
      (by linarith)
    rintro b _ ⟨⟨x,y,z⟩,n⟩
    unfold collide at n
    by_cases u : P 1 b ≤ a
    · exact Or.inl ⟨x,u⟩
    by_cases v : Q 2 b ≤ a
    · exact Or.inr (Or.inl ⟨y,v⟩)
    exact Or.inr (Or.inr ⟨z,le_of_not_gt
      (fun g => n ⟨(lt_of_not_ge u).le,(lt_of_not_ge v).le,g.le⟩)⟩)
  refine le_trans (cover_three _ hμ ?_ low ((wrong_colors _ hμ rep).trans hl) sm) (by linarith)
  rintro b _ ⟨act,n⟩
  by_cases t : collide a (P 1) (Q 2) (U 3) b
  · apply Or.inr
    by_cases g : (P 2 b < a ∧ P 3 b < a) ∧ (Q 1 b < a ∧ Q 3 b < a) ∧ (U 1 b < a ∧ U 2 b < a)
    · apply Or.inr
      have i : 1-3*a ≥ P 1 b ∧ 1-3*a ≥ Q 2 b ∧ 1-3*a ≥ U 3 b := by
        have x : ¬(1-3*a < P 1 b ∨ 1-3*a < Q 2 b ∨ 1-3*a < U 3 b) :=
          fun c => n ⟨g.1,g.2.1,g.2.2,c⟩
        push Not at x
        exact x
      exact ⟨by linarith [g.1.1,g.1.2,hp b],t.1,
        by linarith [g.2.1.1,g.2.1.2,hq b],t.2.1,
        by linarith [g.2.2.1,g.2.2.2,hu b],t.2.2⟩
    exact Or.inl ⟨t,g⟩
  exact Or.inl ⟨act,t⟩

#print axioms line_bound
#print axioms line_absent
#print axioms clean_estimate
end ConcreteF.Fluct
