import ResidualTransfer

/-!
# Common rounding of outer samples

For a fixed arithmetic experiment the same continuum point is rounded
for all exponent choices. Its tuple of rounded values has finite range,
so one joint finite law suffices. The two independent samples from that
law must be kept outside the exponent average.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {k I A G : Type} [Field k] [Fintype I]
variable {z : k} {e : ℕ} {t σ : ℝ}

def scalar (q : ScalarLaw z e t) : Law k := Law.pack q.p q.law Subtype.val

def Coupled (q : G → ScalarLaw z e t) (p : Law A) (r : A → G → k) : Prop :=
  ∀ g F, (scalar (q g)).eval F = p.eval (fun a => F (r a g))

def shifted (q : G → ScalarLaw z e t) (c : k × k) (x y : G → k) : Profile G k :=
  fun g => (scalar (q g)).map fun b => b - c.1*x g - c.2*y g

variable (T : Table k) (m c l u : I → k) (w : I → ℝ)
  (hw : ∀ i, 0 ≤ w i) (f : Vectors T I)

theorem rowTest_formula (q : ScalarLaw z e t) :
    rowTest T w m c l u q f =
    (scalar q).eval (fun x => (scalar q).eval (fun y =>
      wgt w (fun i => sqNorm T (readLaw T m c ((scalar q).map
        (fun a => a-l i*x-u i*y)) f i)))) := by
  rw [rowTest,energy_eq]
  rfl

omit [Field k] in
private theorem grouping (l u : I → k) (pairs : Finset (k × k))
    (hp : ∀ i, (l i,u i) ∈ pairs) (r : Law k)
    (F : k → k → k × k → I → ℝ) (hn : ∀ x y b i, 0 ≤ F x y b i) :
    r.eval (fun x => r.eval (fun y => ∑ i, F x y (l i,u i) i)) ≤
      ∑ b ∈ pairs, r.eval (fun x => r.eval (fun y => ∑ i, F x y b i)) := by
  have sw (g : k → k × k → ℝ) :
      r.eval (fun x => ∑ b ∈ pairs, g x b) = ∑ b ∈ pairs, r.eval (fun x => g x b) := by
    simp only [Law.eval,wgt, Function.comp_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [← sw (fun x b => r.eval (fun y => ∑ i, F x y b i))]
  apply Law.mono
  intro x
  rw [← sw (fun y b => ∑ i, F x y b i)]
  apply Law.mono
  intro y
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun b => F x y b i) (fun b _ => hn _ _ _ _) (hp i)

include hw in
theorem rowTest_pairs (q : ScalarLaw z e t) (pairs : Finset (k × k))
    (hp : ∀ i, (l i,u i) ∈ pairs) :
    rowTest T w m c l u q f ≤
      ∑ b ∈ pairs, (scalar q).eval (fun x => (scalar q).eval (fun y =>
        familySq T w (readLaw T m c ((scalar q).map
          (fun a => a-b.1*x-b.2*y)) f))) := by
  rw [rowTest_formula]
  exact grouping l u pairs hp (scalar q)
    (fun x y b i => w i * sqNorm T (readLaw T m c ((scalar q).map
      (fun a => a-b.1*x-b.2*y)) f i))
    (fun _ _ _ i => mul_nonneg (hw i) (sqNorm_nn _ _))

variable [Fintype G] [CommGroup G]

theorem pair_transfer {p : Law A} {r : A → G → k} {q : G → ScalarLaw z e t}
    (h : Coupled q p r) (b : k × k) :
    (𝔼 g, (scalar (q g)).eval (fun x => (scalar (q g)).eval (fun y =>
        familySq T w (readLaw T m c ((scalar (q g)).map
          (fun a => a-b.1*x-b.2*y)) f)))) =
      p.eval (fun x => p.eval (fun y =>
        cost T w m c f (shifted q b (r x) (r y)))) := by
  let F (g : G) (x y : A) := familySq T w (readLaw T m c (shifted q b (r x) (r y) g) f)
  calc
    _ = (𝔼 g, p.eval (fun x => p.eval (F g x))) := by
      refine Finset.expect_congr rfl fun g _ => ?_
      rw [h g]
      exact p.change fun _ => h g _
    _ = p.eval (fun x => 𝔼 g, p.eval (F g x)) :=
      p.swap_mean (fun g x => p.eval (F g x))
    _ = _ := p.change fun x => p.swap_mean (fun g y => F g x y)

include hw in
theorem select_law {p : Law A} {r : A → G → k} {q : G → ScalarLaw z e t}
    (h : Coupled q p r) (pairs : Finset (k × k)) (hp : ∀ i, (l i,u i) ∈ pairs)
    {d : ℝ} (hd : (pairs.card : ℝ) ≤ d) (ht : 0 < t) (hσ : 0 ≤ σ)
    (bound : ∀ b ∈ pairs, ∀ x y : A, cost T w m c f (shifted q b (r x) (r y)) ≤ σ+50*t) :
    ∃ g, rowTest T w m c l u (q g) f ≤ d * (σ+60*t) := by
  obtain ⟨g,hg⟩ := (Law.uniform G).exists_le (fun g => rowTest T w m c l u (q g) f)
  rw [Law.uniform_eval] at hg
  refine ⟨g,hg.trans ((expect_mono fun g => rowTest_pairs T m c l u w hw f (q g) pairs hp).trans ?_)⟩
  rw [Finset.expect_sum_comm]
  apply le_trans (b := ∑ _b ∈ pairs, (σ+60*t))
  · apply Finset.sum_le_sum
    intro b hb
    rw [pair_transfer T m c w f h b]
    exact p.le fun x => p.le fun y => (bound b hb x y).trans (by linarith only [ht])
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

#print axioms rowTest_pairs
#print axioms pair_transfer
#print axioms select_law
end ConcreteF.TriEnergy.Residual
