import PencilTargets

/-!
# Joint positive witness on the full event of regular certificates

Use all nine-tuples in the prescribed list. The common place window
is chosen only after the thresholds and drift requests. The threshold
of the final witness depends solely on the list and the loss.
-/
open scoped Classical BigOperators
open ExplicitCurve
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Windows
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.SecondChart (Bdd sec Pick fromNine reps_of_certificate)
open ConcreteF.JointWindow (UnitVector)
noncomputable section
namespace ConcreteF.Pencil

set_option maxHeartbeats 1150000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

abbrev Code (u : ℕ) := (Fin 3 × Fin 3) → ↥(points u)
def realize (u : ℕ) (c : Code u) : Nine := fun j => (c j).val
def total (u : ℕ) := Fintype.card (Code u)
def price (u : ℕ) (α : ℝ) := α/(total u:ℝ)
def threshold (u : ℕ) (α : ℝ) := outcome (price u α)/(total u:ℝ)
def weight (u : ℕ) (_ : Code u) := (total u:ℝ)⁻¹

theorem total_ne (u : ℕ) : 0 < total u := by
  have e : RatFunc.C (0:Ground) ∈ opSet omegaK u := by rw [map_zero]; exact opSet_zero _ _
  let a : ↥(points u) := ⟨(0,0),(mem_points _).mpr ⟨e,e⟩⟩
  have ne : Nonempty (Code u) := ⟨fun _ => a⟩
  exact Fintype.card_pos

theorem total_pos (u : ℕ) : (0:ℝ) < total u := Nat.cast_pos.mpr (total_ne _)

theorem price_full (u : ℕ) (α : ℝ) : (total u:ℝ)*price u α = α :=
  mul_div_cancel₀ _ (total_pos _).ne'

theorem equal_weights (u : ℕ) : IsLaw (weight u) := by
  refine ⟨fun _ => inv_nonneg.mpr (total_pos _).le,?_⟩
  rw [show (∑ i, weight u i) = ∑ _i : Code u, (total u:ℝ)⁻¹ from rfl,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (total_pos _).ne'

theorem realize_small (u : ℕ) (c : Code u) (i) : Bdd omegaK u (realize u c i) :=
  (mem_points _).mp (c i).property

variable {T : Table Ground} {α η : ℝ} {u A d c : ℕ} {K : Size}

theorem actual {j : T.Active} (h : Cert (plane u) (T.colors j)) :
    ∃ i : Code u, present T (realize u i) j := by
  obtain ⟨r,q⟩ := reps_of_certificate h
  let i : Code u := fun a => ⟨r a,q.mem _⟩
  have mem (a) : r a ∈ fromNine r := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  exact ⟨i,mem,fun a => Finset.mem_image_of_mem _ (mem a),q.named.color,q.named.height⟩

theorem threshold_pos (h : Range u A (price u α) η) : 0 < threshold u α :=
  div_pos (outcome_pos h.ha h.ha1) (total_pos _)

variable {g : Code u → T.Point → ℝ}

theorem mixed_unit (hg : ∀ i, UnitVector T (g i)) :
    UnitVector T (mix T (weight u) g) :=
  ⟨finiteVec_mix T _ (fun i => (hg i).finite),mix_nn T (equal_weights _) (fun i => (hg i).nn),
    fun j => (equal_weights _).le (fun i => (hg i).upper j),
    (rootNorm_mix_le T (equal_weights _) (fun i => (hg i).finite)).trans
      ((equal_weights _).le fun i => (hg i).norm)⟩

theorem mixed_drift (hg : ∀ i, UnitVector T (g i)) (q : Posn Ground)
    (h : ∀ i, rootNorm T (shift T q (g i)-g i) ≤ η) :
    rootNorm T (shift T q (mix T (weight u) g)-mix T (weight u) g) ≤ η := by
  rw [shift_mix,←mix_sub]
  exact (rootNorm_mix_le T (equal_weights _) (fun i => ((hg i).finite.shift q).sub
    (hg i).finite)).trans ((equal_weights _).le h)

theorem mixed_coverage (hg : ∀ i, UnitVector T (g i))
    (miss : ∀ i, mass T.wt (fun j => present T (realize u i) j ∧
      g i (row T T.core j) < outcome (price u α)) ≤ price u α) :
    mass T.wt (fun j => Cert (plane u) (T.colors j) ∧
      mix T (weight u) g (row T T.core j) < threshold u α) ≤ α := by
  let F := fun i j => present T (realize u i) j ∧ g i (row T T.core j) < outcome (price u α)
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le _ T.wt_nn F).trans ?_)
  · rintro j ⟨cert,low⟩
    obtain ⟨i,hi⟩ := actual (T:=T) (j:=j) cert
    have bound (x : T.Point) : g i x / (total u:ℝ) ≤ mix T (weight u) g x := by
      rw [div_eq_mul_inv,mul_comm]
      exact Finset.single_le_sum (f := fun k => weight u k * g k x)
        (fun k _ => mul_nonneg ((equal_weights _).nn k) ((hg k).nn _)) (Finset.mem_univ i)
    exact ⟨i,hi,(div_lt_div_iff_of_pos_right (total_pos u)).mp ((bound _).trans_lt low)⟩
  refine (Finset.sum_le_sum (fun i _ => miss i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact price_full _ _

theorem all_certificates (K : Size) (h : Range u A (price u α) η)
    (few : total u*27 ≤ count A)
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 4 (adjusted (price u α) η K) A + 3*u + 30 ≤ d) :
    ∃ c, A ≤ c ∧ pencilCost (price u α) η (K c) ≤ H 4 (adjusted (price u α) η K) A ∧
    ∃ w : T.Point → ℝ, UnitVector T w ∧
      Joint T w (sites c) (pencilWidth u c (price u α) η) (u+4) (K c) η ∧
      mass T.wt (fun j => Cert (plane u) (T.colors j) ∧
        w (row T T.core j) < threshold u α) ≤ α := by
  obtain ⟨c,ac,kc,good⟩ := family K h (realize u) (realize_small u) few test ex lim
  choose g unit joint loss using good
  refine ⟨c,ac,kc,mix T (weight u) g,mixed_unit unit,?_,mixed_coverage unit loss⟩
  exact fun z hz => ⟨fun a ha => mixed_drift unit _ (fun i => (joint i z hz).1 a ha),
    fun a ha => mixed_drift unit _ (fun i => (joint i z hz).2 a ha)⟩

#print axioms actual
#print axioms mixed_coverage
#print axioms all_certificates
end ConcreteF.Pencil
