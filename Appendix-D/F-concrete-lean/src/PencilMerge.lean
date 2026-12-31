import PencilCommon
import ChartCertRows

/-!
# Averaging the joint witnesses over the possible triples of sides

Index the 81 occurrences even if some sides are horizontal. They can
then be assigned the zero function. The normalization of every average
is independent of the number of eligible occurrences.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Signed (Places)
open ConcreteF.SecondChart (Pick NineReps Bdd det)
open ConcreteF.JointWindow (Near Across UnitVector Valid)
noncomputable section
namespace ConcreteF.Pencil
set_option maxHeartbeats 1000000
set_option maxRecDepth 3700

abbrev Occ := Pick × Fin 3
abbrev Three := Occ × Occ × Occ
def M : ℕ := 81^3

theorem all_three : Fintype.card Three = M := by
  simp only [Three,Occ,Fintype.card_prod,Fintype.card_fin,M]
  rfl

def uniform (_ : Three) : ℝ := (M:ℝ)⁻¹
theorem M_pos : 0 < (M:ℝ) := by unfold M; positivity

theorem uniform_law : IsLaw uniform := by
  refine ⟨fun _ => inv_nonneg.mpr M_pos.le,?_⟩
  simp only [uniform,Finset.sum_const,Finset.card_univ,all_three,nsmul_eq_mul]
  exact mul_inv_cancel₀ M_pos.ne'

variable {T : Table Ground} {S : Places} {d D : ℕ} {β τ η v : ℝ}

theorem unit_zero (T : Table Ground) : UnitVector T 0 :=
  ⟨finiteVec_zero _,le_rfl,fun _ => zero_le_one,by rw [rootNorm_zero]; norm_num⟩

theorem joint_zero (T : Table Ground) (S : Places) (v : ℝ) (d D : ℕ) (η : ℝ) (p : 0 ≤ η) :
    Joint T 0 S v d D η := by
  have h (q : Posn Ground) : rootNorm T (shift T q 0-0) ≤ η := by
    have eq : shift T q 0 = 0 := rfl
    simpa only [eq, sub_zero,rootNorm_zero] using p
  exact fun _ _ => ⟨fun _ _ => h _,fun _ _ => h _⟩

variable {w : Three → T.Point → ℝ}

theorem unit_mix (hw : ∀ i, UnitVector T (w i)) : UnitVector T (mix T uniform w) :=
  ⟨finiteVec_mix T uniform (fun i => (hw i).finite),
    mix_nn T uniform_law (fun i => (hw i).nn),fun j => uniform_law.le (fun i => (hw i).upper j),
    (rootNorm_mix_le T uniform_law (fun i => (hw i).finite)).trans
      (uniform_law.le fun i => (hw i).norm)⟩

theorem average_drift (hw : ∀ i, UnitVector T (w i)) (q : Posn Ground)
    (drift : ∀ j, rootNorm T (shift T q (w j)-w j) ≤ η) :
    rootNorm T (shift T q (mix T uniform w)-mix T uniform w) ≤ η := by
  rw [shift_mix,←mix_sub]
  exact (rootNorm_mix_le T uniform_law (fun i => ((hw i).finite.shift q).sub
    (hw i).finite)).trans (uniform_law.le drift)

theorem joint_mix (hw : ∀ i, UnitVector T (w i)) (jd : ∀ i, Joint T (w i) S v d D η) :
    Joint T (mix T uniform w) S v d D η :=
  fun z hz => ⟨fun a h => average_drift hw _ (fun j => (jd j z hz).1 a h),
    fun a h => average_drift hw _ (fun j => (jd j z hz).2 a h)⟩

theorem mix_lower (hw : ∀ i, UnitVector T (w i)) (x : T.Point) (i : Three) :
    w i x / (M:ℝ) ≤ mix T uniform w x := by
  rw [div_eq_mul_inv,mul_comm]
  exact Finset.single_le_sum (f:=fun j => uniform j * w j x)
    (fun j _ => mul_nonneg (uniform_law.nn _) ((hw j).nn x)) (Finset.mem_univ i)

def holds (T : Table Ground) (L : Occ → Pt Ground) (f : Occ → T.Point → ℝ)
    (τ : ℝ) (j : Three) (i : T.Active) :=
  det (L j.1) (L j.2.1) (L j.2.2) ≠ 0 ∧
  τ ≤ f j.1 (row T T.core i) ∧ τ ≤ f j.2.1 (row T T.core i) ∧
  τ ≤ f j.2.2 (row T T.core i)

variable {L : Occ → Pt Ground} {f : Occ → T.Point → ℝ}

theorem merge (hp : Valid β τ η) (hs : S.Nonempty) (hv : 0 < v) (ho : v ≤ 1)
    (big : primeP ≤ d) (room : d+5 ≤ D) (short : ∀ j, Bdd omegaK d (L j))
    (unit : ∀ j, UnitVector T (f j)) (near : ∀ i, Near T (f i) (rowOp (L i).2 (L i).1)
      S v (fullCost β τ η D) (initialRate β τ η)) :
    ∃ w : T.Point → ℝ, UnitVector T w ∧ Joint T w S (finalWidth d β τ η v) d D η ∧
      mass T.wt (fun i => (∃ j, holds T L f τ j i) ∧
        w (row T T.core i) < height β τ / M) ≤ M*(2*β) := by
  have atIndex (j : Three) :
      ∃ w : T.Point → ℝ, UnitVector T w ∧ Joint T w S (finalWidth d β τ η v) d D η ∧
      mass T.wt (fun i => holds T L f τ j i ∧ w (row T T.core i) < height β τ) ≤ 2*β := by
    by_cases ok : det (L j.1) (L j.2.1) (L j.2.2) ≠ 0
    · obtain ⟨g,gv,gm,m⟩ := triple hp hs hv ho big room ok
        (short _) (short _) (short _) (unit _) (unit _) (unit _) (near _) (near _) (near _)
      exact ⟨g,gv,gm,(mass_mono T.wt_nn fun _ h =>
        ⟨h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2⟩).trans m.le⟩
    refine ⟨0,unit_zero _,joint_zero _ _ _ _ _ _ hp.drift.le,?_⟩
    have no (i) : ¬(holds T L f τ j i ∧ (0:T.Point → ℝ) (row T T.core i) < height β τ) :=
      fun h => ok h.1.1
    simp only [mass,flag_false (no _),mul_zero,Finset.sum_const_zero]
    exact mul_nonneg (by norm_num) hp.pos.le
  choose w wu wj miss using atIndex
  refine ⟨mix T uniform w,unit_mix wu,joint_mix wu wj,?_⟩
  let P := fun j i => holds T L f τ j i ∧ w j (row T T.core i) < height β τ
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le _ T.wt_nn P).trans ?_)
  · rintro i ⟨⟨j,h⟩,low⟩
    exact ⟨j,h,(div_lt_div_iff_of_pos_right M_pos).mp ((mix_lower wu _ j).trans_lt low)⟩
  refine (Finset.sum_le_sum (fun i _ => miss i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,all_three,nsmul_eq_mul]

#print axioms unit_mix
#print axioms joint_mix
#print axioms merge
end ConcreteF.Pencil
