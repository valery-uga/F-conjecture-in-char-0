import FixedCover

/-!
# One window for every configuration on a prescribed line

The loss and reciprocal threshold are determined before the desired
drift for the base action. The width and place set may depend on that
drift. The last depth is available for subsequent choices of motions.
-/
open scoped Classical
open ExplicitCurve (H E P Size count)
open ConcreteF.Final ConcreteF.Pencil ConcreteF.TriEnergy ConcreteF.Windows
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.JointWindow (Near UnitVector)
open ConcreteF.SecondChart (Bdd Pick)
noncomputable section
namespace ConcreteF.FixedPencil
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {L : Pt Ground} {α η : ℝ} {u A d b : ℕ}

theorem same_time (K : Size) (q : Paid u A α η) (short : Bdd omegaK (u+4) L)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 6 K A ≤ d) :
    ∃ c, A ≤ c ∧ H 2 K (E c) ≤ H 6 K A ∧
      ∀ j : Code u, ∃ w : T.Point → ℝ, UnitVector T w ∧
        Near T w (rowOp L.2 L.1) (sites c) (pencilWidth u c (price u α) η) (H 2 K (E c)) η ∧
        mass T.wt (fun i => formed T L (realize u j) i ∧
          w (row T T.core i) < outcome (price u α)/2) ≤ price u α := by
  have h := q.range
  have le := h.input
  have many : Fintype.card (Code u × Pick) ≤ count A := by
    rw [Fintype.card_prod,SecondChart.pick_count]
    exact q.many
  have bound := (priced K h.big h.input).trans lim
  obtain ⟨c,ac,kc,w⟩ := common (fun i : Code u × Pick => X (realize u i.1) i.2)
    (fun i => Y (realize u i.1) i.2) (fun i => Z (realize u i.1) i.2)
    (H 4 K) h.big h.degree h.coeff h.flat (by omega)
    (fun i => realize_small u _ _) (fun i => realize_small u _ _) (fun i => realize_small u _ _)
    many (portion_pos h.ha) (portion_le h.ha1) (initial_pos h.valid)
    h.tol test expanded bound
  have dep : u+4+5 ≤ H 2 K (E c) := le.trans (ac.trans ((E.grows c).trans ((H 2 K).grows _)))
  have has := spend K (h.big.trans ac) (q.first.trans ac) (q.next.trans ac)
  have dx : H 4 (H 4 K) A ≤ H 6 K A :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ 30).trans (priced K h.big h.input))
  refine ⟨c,ac,(cost_ge _ _ _).trans (has.trans (kc.trans dx)),fun j => ?_⟩
  exact one h (realize_small u j) short ac dep (fun i => restrict_depth (w (j,i)) has)

def existsAt (T : Table Ground) (L : Pt Ground) (u : ℕ) (i : T.Active) :=
  ∃ j : Code u, formed T L (realize u j) i

theorem averaged {g : Code u → T.Point → ℝ} (hg : ∀ i, UnitVector T (g i))
    (miss : ∀ i, mass T.wt (fun j => formed T L (realize u i) j ∧
      g i (row T T.core j) < outcome (price u α)/2) ≤ price u α) :
    mass T.wt (fun j => existsAt T L u j ∧
      mix T (weight u) g (row T T.core j) < threshold u α/2) ≤ α := by
  let F := fun i j => formed T L (realize u i) j ∧ g i (row T T.core j) < outcome (price u α)/2
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le _ T.wt_nn F).trans ?_)
  · rintro j ⟨⟨i,hi⟩,low⟩
    have bound (x : T.Point) : g i x / (total u:ℝ) ≤ mix T (weight u) g x := by
      rw [div_eq_mul_inv,mul_comm]
      exact Finset.single_le_sum (f := fun k => weight u k * g k x)
        (fun k _ => mul_nonneg ((equal_weights _).nn k) ((hg k).nn _)) (Finset.mem_univ i)
    rw [threshold,div_right_comm] at low
    exact ⟨i,hi,(div_lt_div_iff_of_pos_right (total_pos u)).mp ((bound _).trans_lt low)⟩
  refine (Finset.sum_le_sum (fun i _ => miss i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact price_full _ _

theorem prepared (K : Size) (q : Paid u A α η) (short : Bdd omegaK (u+4) L)
    (core : Core T) (lim : H 6 K A ≤ actionDepth) :
    ∃ c, A ≤ c ∧ H 2 K (E c) ≤ H 6 K A ∧
    ∃ w : T.Point → ℝ, UnitVector T w ∧
      Near T w (rowOp L.2 L.1) (sites c) (pencilWidth u c (price u α) η) (H 2 K (E c)) η ∧
      mass T.wt (fun i => existsAt T L u i ∧ w (row T T.core i) < threshold u α/2) ≤ α := by
  obtain ⟨c,ac,kc,h⟩ := same_time K q short core.tests core.expand lim
  choose g unit dr miss using h
  exact ⟨c,ac,kc,mix T (weight u) g,mixed_unit unit,
    fun _ hr => mixed_drift unit _ (fun i => dr i _ hr),averaged unit miss⟩

theorem actual {t : ℕ} (K : Size) (core : Core T) (big : primeP ≤ u)
    (le : u ≤ t) (tb : t ≤ b)
    (short : Bdd omegaK (u+4) L) (la : (t:ℝ)⁻¹ ≤ α) (ha : α ≤ 1)
    (he : (b:ℝ)⁻¹ ≤ η) (he1 : η ≤ 1) (room : H 6 K (E b) ≤ actionDepth) :
    ∃ r, E b ≤ r ∧ K r ≤ H 6 K (E b) ∧
    ∃ w : T.Point → ℝ, UnitVector T w ∧
      Near T w (rowOp L.2 L.1) (sites r) (r:ℝ)⁻¹ (K r) η ∧
      mass T.wt (fun i => existsAt T L u i ∧ w (row T T.core i) < (E t:ℝ)⁻¹/2) ≤ α := by
  have ub := le.trans tb
  have ab := (WordEst.inv_mono (Regular.p100 (big.trans le)) tb).trans la
  have q := Regular.full_payment big ub ab ha ((Regular.Rate.small (big.trans ub) he).grow
    (by decide : 0 ≤ 1)) he1
  obtain ⟨c,ac,kc,w,unit,near,miss⟩ := prepared K q short core room
  have h := q.range
  have sz := width_paid h.degree (h.input.trans ac) (q.first.trans ac) (q.next.trans ac)
  have kd : K (E c) ≤ H 2 K (E c) := ExplicitCurve.pays_call (H 2) K _
  refine ⟨E c,ac.trans (E.grows c),kd.trans kc,w,unit,?_,?_⟩
  · exact near.weaken (sites_mono (E.grows c)) sz kd le_rfl
  exact (mass_mono T.wt_nn (fun _ j => ⟨j.1,j.2.trans_le
    (div_le_div_of_nonneg_right (Regular.threshold_rate big le la ha) (by norm_num))⟩)).trans miss

#print axioms actual
end ConcreteF.FixedPencil
