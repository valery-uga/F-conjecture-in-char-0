import GridDominate

/-! Integrating the common discrepancies costs no factor for the size of the list of later requests. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch.Dom
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}
variable {a e z h s₀ : ℚ}
open NumberField ConcreteF.CRT
variable {D L M N : ℕ} {i : ℤ}

open scoped BigOperators
variable {k : ℚ} {z₀ : Pair} {m' : ℕ}

def wrong (T : Table Ground) (A : T.Active → Prop) (s : ℚ) (i : T.Active)
    (k : Fin 3) (z : Pair) :=
  flag (A i ∧ T.colors i (tested s z.1 z.2 k) ≠ T.colors i (center s k))

theorem outer_ne (hn : 0 < n) (hl : 0 < L) (M) : (outer M n L).Nonempty := by
  rw [←Finset.card_pos,outer,card_square (Nat.mul_pos hn hl)]; positivity

theorem mean_mass (big : primeP ≤ d) (hl : 0 < L) (ld : L ≤ d) (md : M ≤ d)
    (sz : ((M:ℚ)+4)*radius L ≤ radius x) (fit : gridCap d ≤ n)
    (quiet : Quiet T A s₀ x n ε) (k : Fin 3) :
    ∑ i, T.wt i * right big L M (wrong T A s₀ i k) ≤ ε := by
  have each (u : Exps d) :
      (𝔼 z ∈ outer M (ticks big u) L, ∑ i, T.wt i * wrong T A s₀ i k z) ≤ ε := by
    have pos := (ticks_spec big u).2.1
    refine Finset.expect_le (outer_ne pos hl _) ?_
    intro z h
    obtain ⟨a,b⟩ := outer_short big md ld u h
    obtain ⟨p,q⟩ := outer_size pos hl h
    exact quiet k _ _ (a.mono fit) (b.mono fit) (p.trans sz) (q.trans sz)
  have all := Finset.expect_le Finset.univ_nonempty (fun u _ => each u)
  simpa only [right,Finset.expect_sum_comm,←Finset.mul_expect] using all

theorem union_mass (big : primeP ≤ d) (hl : 0 < L) (ld : L ≤ d) (md : M ≤ d)
    (sz : ((M:ℚ)+4)*radius L ≤ radius x) (fit : gridCap d ≤ n)
    (quiet : Quiet T A s₀ x n ε)
    (fail : ∀ i, 0 < T.wt i → B i → ∃ q : Fin 3 → Request d L M,
      ∀ z, Light (gridCap d) z → Fits (radius L) z →
        ∃ k, wrong T A s₀ i k ((q k).map z) = 1) :
    mass T.wt B ≤ 6*factor M*ε := by
  have nn (i k z) : 0 ≤ wrong T A s₀ i k z := flag_nn _
  have one (i k z) : wrong T A s₀ i k z ≤ 1 := by unfold wrong flag; split <;> norm_num
  have f := factor_nn M
  have high (i) : T.wt i * flag (B i) ≤
      2*factor M*∑ k, T.wt i * right big L M (wrong T A s₀ i k) := by
    rw [←Finset.mul_sum,mul_left_comm]
    rcases (T.wt_nn i).eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ h.le
    by_cases b : B i
    · rw [flag_true b]
      obtain ⟨q,yes⟩ := fail i h b
      exact three big hl ld q _ (nn i) (one i) yes
    rw [flag_false b]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => right_nn big L M (nn i k))
  refine (Finset.sum_le_sum (fun i _ => high i)).trans ?_
  rw [←Finset.mul_sum,Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
    mean_mass big hl ld md sz fit quiet k) (by positivity : (0:ℝ) ≤ 2*factor M)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

#print axioms union_mass
end ConcreteF.Windows.Arch.Dom

