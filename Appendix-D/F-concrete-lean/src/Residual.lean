import ResidualRounded

/-!
# The finite scalar criterion for the arithmetic step

The input of this theorem is entirely scalar. It contains no table,
measure on colorings, test vector, representation, or choice of minimizing
coefficients. The cyclic exponent group accounts for endpoint errors
through the scalar Near comparisons. Once the arrays are supplied, this
proves the quadratic estimate and its transfer to the actual law in
Tree.Experiment, including the choice of a single exponent for every
distinct coefficient pair.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {k I J G K A : Type} [Field k] [CommGroup G] [Fintype G]
    [Fintype K] [Nonempty K] [Fintype I] {z : k} {e : ℕ} {t σ d : ℝ}

/-- A finite experiment in one round. The law on the outer samples is
drawn before the exponent. Its image at g is the exact rounded law q g. -/
structure Round (U V : Profile G k) (S : K → Finset kˣ)
    (pairs : Finset (k × k)) (P : ScalarLaw z e t → Prop) where
  outer : Law A
  draw : A → G → k
  q : G → ScalarLaw z e t
  allowed : ∀ g, P (q g)
  coupled : Coupled q outer draw
  components : k × k → A → A → K → Profile G k
  rounding : ∀ b ∈ pairs, ∀ x y, Near (4*t) (shifted q b (draw x) (draw y))
    (blendLaw (Law.uniform K) (components b x y))
  good : ∀ b ∈ pairs, ∀ x y, ∃ exc : Finset K, exc.card ≤ 2 ∧
    ∀ i, i ∉ exc → Local t (S i) U V (components b x y i)

variable {U V : Profile G k} {S : K → Finset kˣ} {pairs : Finset (k × k)}
  {P : ScalarLaw z e t → Prop} {T : Table k} {m c l u : I → k} {w : I → ℝ}
  {f : Vectors T I}

/-- Formula (8), followed by the comparison to the true rounded shifts. -/
theorem Round.cost_shifted (r : Round (A := A) U V S pairs P)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, FiniteVec T (f i)) (size : familySq T w f ≤ 1)
    (ht : 0 < t) (hσ : 0 ≤ σ) (count : 2 ≤ (Fintype.card K:ℝ)*t)
    (gap : cost T w m c f V ≤ cost T w m c f U + t)
    (small : ∀ i, Small T w m c f σ (S i))
    (b : k × k) (hb : b ∈ pairs) (x y : A) :
    cost T w m c f (shifted r.q b (r.draw x) (r.draw y)) ≤ σ + 50*t := by
  have a := averaged_transfer T m c hf w hw size ht hσ count gap S small
    (r.components b x y) (r.good b hb x y)
  have cmp := (abs_le.mp (cost_near T m c hf w hw size (r.rounding b hb x y))).2
  linarith only [a,cmp]

/-- The reference profiles and the choice of which child lists to use
are fixed before any hypothesis on cancellation is introduced. -/
structure Scheme (G K A : Type) [CommGroup G] [Fintype G] [Fintype K] [Nonempty K]
    (o : Offer kˣ J) (pairs : Finset (k × k)) (P : ScalarLaw z e t → Prop) where
  rounds : ℕ
  enough : 1 < (rounds:ℝ)*t
  count : 2 ≤ (Fintype.card K:ℝ)*t
  rho : ℕ → Profile G k
  call : ℕ → K → J
  data : ∀ j, j < rounds → Round (A := A) (rho j) (rho (j+1))
    (fun i => o.lists (call j i)) pairs P

variable {o : Offer kˣ J}

theorem Scheme.experiment (a : Scheme G K A o pairs P)
    (T : Table k) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (m c l u : I → k)
    (hp : ∀ i, (l i,u i) ∈ pairs) (hd : (pairs.card:ℝ) ≤ d)
    (ht : 0 < t) :
    Experiment T w m c l u o d P := by
  intro f hf size σ hσ _ small
  let Q := fun i => cost T w m c f (a.rho i)
  obtain ⟨j,hj,gap⟩ := telescope Q a.enough (cost_nn T m c w hw _)
    ((cost_le T m c hf w hw _).trans size)
  let r := a.data j hj
  have test (i : K) : Small T w m c f σ (o.lists (a.call j i)) := small _
  obtain ⟨g,hit⟩ := select_law T m c l u w hw f r.coupled pairs hp hd ht hσ
    (r.cost_shifted hw hf size ht hσ a.count gap test)
  exact ⟨⟨r.q g,r.allowed g⟩,hit⟩

theorem Scheme.rowArithmetic (a : Scheme G K A o pairs P)
    (T : Table k) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (m c l u : I → k)
    (hp : ∀ i, (l i,u i) ∈ pairs) (hd : (pairs.card:ℝ) ≤ d)
    (ht : 0 < t) :
    RowArithmetic T w m c l u o z e t d :=
  (a.experiment T w hw m c l u hp hd ht).drop

/-- For the horizontal experiment the two components use the same
difference of scalars, so only a single test enters the final factor. -/
theorem Scheme.horizontal (a : Scheme G K A o {(1,0)} P)
    (T : Table k) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (m c : I → k) (ht : 0 < t) :
    Experiment T w m c (fun _ => 1) (fun _ => 0) o 1 P :=
  a.experiment T w hw m c _ _ (fun _ => Finset.mem_singleton_self _) (by simp) ht

#print axioms Round.cost_shifted
#print axioms Scheme.experiment
#print axioms Scheme.rowArithmetic
#print axioms Scheme.horizontal
end ConcreteF.TriEnergy.Residual
