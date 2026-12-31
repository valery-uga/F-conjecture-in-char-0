import ResidualReserve

/-!
# Two draws exclude at most two lists

The sets of newly reserved places are pairwise disjoint. A draw from
the mixture is integral on all but one of these sets. Consequently
every tested linear combination of two draws is integral on all but
two sets. The exceptional pair is independent of the exponent.
-/
open MeasureTheory Set Metric
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.TriEnergy.Residual.Reservation
open Cyclic

variable {A J I P : Type} {K : P → Type} [∀ v, NormedField (K v)]
    {T U : Set P} {g : J → ∀ v, K v} {N : ℕ} {t : ℝ}

def Occupied (R : I → Set P) (p : Space A K) :=
  ∃ i, ∀ j, i ≠ j → Integral (R j) p

theorem Integral.mul {x y : Space A K} (hx : Integral T x) (hy : Integral T y) :
    Integral T (x*y) := by
  intro v hv
  change ‖x.2 v*y.2 v‖ ≤ _
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hy v hv)).trans (hx v hv)

theorem Integral.add [∀ v, IsUltrametricDist (K v)] {x y : Space A K}
    (hx : Integral T x) (hy : Integral T y) : Integral T (x+y) :=
  fun v hv => (IsUltrametricDist.norm_add_le_max (x.2 v) (y.2 v)).trans
    (max_le (hx v hv) (hy v hv))

variable {R : I → Set P}

theorem Occupied.exceptions [∀ v, IsUltrametricDist (K v)] {x y a b : Space A K}
    (hx : Occupied R x) (hy : Occupied R y)
    (ha : ∀ i, Integral (R i) a) (hb : ∀ i, Integral (R i) b) :
    ∃ exc : Finset I, exc.card ≤ 2 ∧ ∀ j, j ∉ exc → Integral (R j) (a*x+b*y) := by
  obtain ⟨i,h⟩ := hx
  obtain ⟨j,k⟩ := hy
  refine ⟨{i,j},?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  intro l hl
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
  exact ((ha l).mul (h l (Ne.symm hl.1))).add ((hb l).mul (k l (Ne.symm hl.2)))

variable [Fintype A] [Fintype P] [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)]
    [∀ v, BorelSpace (K v)] {μ : Measure (Space A K)}

omit [Fintype A] [∀ v, ProperSpace (K v)] in
theorem integral_measurable (T : Set P) : MeasurableSet {x : Space A K | Integral T x} := by
  rw [show {x : Space A K | Integral T x} =
      ⋂ v : ↥T, {x | ‖x.2 v.val‖ ≤ 1} by ext; simp [Integral]]
  exact MeasurableSet.iInter fun v => measurableSet_le
    ((measurable_pi_apply v.val).comp measurable_snd).norm measurable_const

theorem integral_map {d : Space A K} (h : ∀ᵐ x ∂μ, Integral T x)
    (unit : ∀ v ∈ T, d.2 v = 1) : ∀ᵐ x ∂μ.map (fun x => d*x), Integral T x := by
  have m : Measurable (fun x => d*x) := by fun_prop
  have ms : MeasurableSet {x : Space A K | ¬Integral T x} := (integral_measurable T).compl
  rw [ae_iff,Measure.map_apply m ms]
  change μ {x | ¬Integral T (d*x)} = 0
  rw [← ae_iff]
  filter_upwards [h] with x hx
  intro v hv
  change ‖d.2 v * x.2 v‖ ≤ 1
  rw [unit v hv,one_mul]
  exact hx v hv

theorem reservedLaw_integral [Fintype J] (g : J → ∀ v, K v) (N : ℕ)
    (h : ∀ᵐ x ∂μ, Integral U x) (dis : Disjoint T U) :
    ∀ᵐ x ∂reservedLaw T g N μ, Integral U x := by
  apply ae_mixture
  intro n
  exact integral_map (d := radiusFactor A T g n) h
    (fun _ hv => radiusFactor_off T g n (fun h' => disjoint_left.mp dis h' hv))

variable {L : I → Type} [∀ i, Fintype (L i)] (G : ∀ i, L i → ∀ v, K v)

theorem occupied_ae [Fintype I] [Nonempty I]
    (N : ℕ) (h : ∀ i, ∀ᵐ x ∂μ, Integral (R i) x)
    (dis : Pairwise (Function.onFun Disjoint R)) :
    ∀ᵐ x ∂mixture (Law.uniform I) (fun i => reservedLaw (R i) (G i) N μ),
      Occupied R x := by
  refine ae_mixture _ fun i => ?_
  have q : ∀ᵐ x ∂reservedLaw (R i) (G i) N μ, ∀ j, i ≠ j → Integral (R j) x := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases ne : i ≠ j
    · exact (reservedLaw_integral _ N (h j) (dis ne)).mono fun _ hx _ => hx
    exact Filter.Eventually.of_forall fun _ n => (ne n).elim
  exact q.mono fun _ hx => ⟨i,hx⟩

theorem reservedLaw_two [∀ v, IsUltrametricDist (K v)] [IsProbabilityMeasure μ]
    [∀ i, DecidableEq (L i)] (h : ∀ i, Inv (R i) μ)
    (nz : ∀ i j v, G i j v ≠ 0) (wide : 1 ≤ ((N:ℝ)+2)*t)
    {x y a b : Space A K} (hx : Occupied R x) (hy : Occupied R y)
    (ha : ∀ i, Integral (R i) a) (hb : ∀ i, Integral (R i) b) :
    ∃ exc : Finset I, exc.card ≤ 2 ∧ ∀ i, i ∉ exc → ∀ l : L i,
      TV (2*t) (shiftBy (reservedLaw (R i) (G i) N μ) (a*x+b*y))
        ((shiftBy (reservedLaw (R i) (G i) N μ) (a*x+b*y)).map
          fun x => gen A (R i) (G i) l * x) := by
  obtain ⟨exc,small,good⟩ := hx.exceptions hy ha hb
  exact ⟨exc,small,fun i hi l => reservedLaw_shift (h i) (nz i) wide (good i hi) l⟩

#print axioms occupied_ae
#print axioms reservedLaw_two
end ConcreteF.TriEnergy.Residual.Reservation
