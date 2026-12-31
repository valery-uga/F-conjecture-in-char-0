import RayPatternFew
import RayMatrix

/-! Common finite tests on all the allowed pairs, before choosing any row. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.RayLaw ConcreteF.RayMatrix
noncomputable section
namespace ConcreteF.RayPattern
variable {k : Type*} [Field k] {w : k} {d n : ℕ}
    {E pairs : Finset (k×k)} {Y Z : Law k}
    {η ε κ δ : ℝ} {V I Xi : Finset k}

theorem cheap_sum {α : Type*} (a : Finset α) (g : α → k)
    (h : ∀ i, Cheap w d (g i)) : Cheap w (d+a.card) (∑ i ∈ a, g i) := by
  induction a using Finset.induction_on with
  | empty => simpa using cheap_zero w d
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,←Nat.add_assoc]
    exact ((h i).rise (by omega : d ≤ d+a.card)).add ih

theorem shift_cheap (v : Letters E n)
    (cheap : ∀ i ∈ E, Cheap w d i.1 ∧ Cheap w d i.2) :
    Cheap w (d+4+n) (shift B v) := by
  have letter (a : Alpha E) : Cheap w (d+4) (B a) := by
    rcases a with _|(_|pair)
    · exact cheap_zero _ _
    · exact cheap_one _ _
    · obtain ⟨x,y⟩ := cheap pair.val pair.property
      exact (x.inv.sub y.inv).inv.mul (x.inv.rise (by omega))
  have b := cheap_sum (w := w) (d := d+4) Finset.univ (fun i => B (v i)) (fun i => letter _)
  rw [Finset.card_univ,Fintype.card_fin] at b
  exact b

/-- Uniform per-letter estimates. The base and final depths can differ. -/
structure Sampler (w : k) (t u n : ℕ) (V : Finset k) (Y : Law k) (Xi : Finset k)
    (κ ε : ℝ) : Prop where
  rise : t ≤ u
  move : ∃ b : ℝ, 0 ≤ b ∧ n*b ≤ κ/2 ∧ ∀ a : k, Cheap w (t+4) a →
    ∀ f : k → ℝ, UnitBound f → |(𝔼 v ∈ V, f (a+v)) - (𝔼 v ∈ V, f v)| ≤ b
  vsmall : ∀ v ∈ V, Cheap w u v
  translate : ∀ a : k, Cheap w (u+6+n) a → Trans Y ε a
  xi : ∀ r ∈ Y.support, ∀ a : k, Cheap w (u+6+n) a → r+a ≠ 0 → r+a ∈ Xi

variable {t bnd : ℕ}

theorem Sampler.words (T : Sampler w t bnd n V Y Xi κ ε)
    (cheap : ∀ i ∈ E, Cheap w t i.1 ∧ Cheap w t i.2)
    (rev : Bool) (u : k) (hu : u ∈ V) (l : k) (hl : l ∈ V) :
    WordTests (start rev V u) E n (l-u) Y Xi κ ε := by
  obtain ⟨b,bn,small,test⟩ := T.move
  have move (v : Letters E n) : Cheap w (bnd+6+n) (-(shift B v/(l-u))) := by
    have slope := (T.vsmall l hl).sub (T.vsmall u hu)
    have le := T.rise
    have s := (shift_cheap v cheap).rise (by omega : t+4+n ≤ bnd+4+n)
    exact (s.div (slope.rise (by omega))).neg.rise (by omega)
  apply wordTests_of_sampler rev u bn small cheap test (fun v => T.translate _ (move v))
  intro v r hr
  unfold amp
  rw [sub_eq_add_neg]
  exact T.xi _ hr _ (move v)

variable {L D M m : ℕ} {T : ℕ → Law k} {H R : Law k}

/-- Equation (3) for one particular color on one normalized ray. -/
def OnRay (χ : RatFunc k → Fin 4) (h c : k) (T : ℕ → Law k) (R Z : Law k)
    (L : ℕ) (η δ : ℝ) : Prop :=
  ∃ val₀, 4*η ≤ val₀ ∧ val₀ ≤ 1-4*η ∧
    (∀ j < L, Flat (T (j+1)) R (f χ h c) val₀ δ) ∧ Flat Z R (f χ h c) val₀ δ

theorem OnRay.choose [CharZero k] {χ : RatFunc k → Fin 4} {h c : k}
    (onRay : OnRay χ h c T R Z L η δ)
    (size : Sizes η δ D M L m) (tests : Tests T H Z R δ M L)
    (allowed : ∀ e, Allowed T H L e → e ∈ pairs) :
    ∃ E ⊆ pairs, E.Nonempty ∧ E.card ≤ m ∧ OneRay χ h c Z η E := by
  obtain ⟨a,lo,hi,flat,fz⟩ := onRay
  obtain ⟨E,ne,cnt,valid,cover⟩ :=
    one_ray size tests (f_binary χ h c) lo hi flat fz
  exact ⟨E,fun e he => allowed e (valid e he).1,ne,cnt,
    OneRay.of_allowed (fun e he => (valid e he).1) (fun e he => (valid e he).2) cover⟩

/-- Pointwise conclusion needed in Section 6 of Note D. -/
theorem few_of_flat [CharZero k] {S : Finset (RatFunc k)} {J : Type*}
    (rev : Bool) (col : J → RatFunc k → Fin 4) (scalar : J → k)
    (c : k) (W : J → Prop)
    (en : 0 ≤ ε) (small : ε < η) (kp : 0 < κ)
    (size : Sizes η δ D M L m) (tests : Tests T H Z R δ M L)
    (allowed : ∀ e, Allowed T H L e → e ∈ pairs)
    (cheap : ∀ e ∈ pairs, Cheap w t e.1 ∧ Cheap w t e.2)
    (sample : Sampler w t bnd n V Y Xi κ ε)
    (dhj : ∀ E ⊆ pairs, E.Nonempty → E.card ≤ m → DenseLine (Alpha E) n (κ*η))
    (ready : ∀ j, W j → ∀ E ⊆ pairs,
      TestsAt S (col j) w d (scalar j) c Z ε E I Xi)
    (flat : ∀ j, W j → OnRay (col j) (scalar j) c T R Z L η δ) :
    RayCount.Few rev V (fun j => Eligible (col j) (scalar j) c Y Z η I) W κ := by
  apply few rev col scalar W (S := S) (w := w) (d := d) (n := n) (Xi := Xi) en small kp
  intro j hj
  obtain ⟨E,sub,ne,cnt,ray⟩ := (flat j hj).choose size tests allowed
  exact ⟨E,ready j hj E sub,ray,dhj E sub ne cnt,fun u hu l hl _ =>
    sample.words (fun i hi => cheap i (sub hi)) rev u hu l hl⟩

#print axioms shift_cheap
#print axioms Sampler.words
#print axioms OnRay.choose
#print axioms few_of_flat
end ConcreteF.RayPattern
