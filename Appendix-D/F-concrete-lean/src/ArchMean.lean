import ArchQuiet

/-! A uniform average of finite vectors and the cost of moving the sampling interval. -/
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
namespace ConcreteF.Windows.Arch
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

open JointWindow (UnitVector Across)
open ConcreteF.TriEnergy.Tree (equalLaw equalLaw_law)
variable {L M N : ℕ} {F G : ℕ → T.Point → ℝ}

def avg (T : Table Ground) (L : ℕ) (F : ℕ → T.Point → ℝ) :=
  mix T (equalLaw L) (fun i => F i.val)

theorem avg_sum (T : Table Ground) (L : ℕ) (F : ℕ → T.Point → ℝ) :
    avg T L F = (L:ℝ)⁻¹ • ∑ i ∈ Finset.range L, F i := by
  rw [avg,mix_eq_sum]
  simp only [equalLaw,←Finset.smul_sum,Fin.sum_univ_eq_sum_range]

theorem avg_unit (hL : 0 < L) (f : ∀ i, UnitVector T (F i)) :
    UnitVector T (avg T L F) := by
  have law := equalLaw_law hL
  refine ⟨finiteVec_mix T _ (fun i => (f i.val).finite),mix_nn T law (fun i => (f i.val).nn),?_,?_⟩
  · intro u
    exact (wgt_mono law.nn (fun i => (f i.val).upper u)).trans_eq (law.const _)
  exact (rootNorm_mix_le T law (fun i => (f i.val).finite)).trans
    ((wgt_mono law.nn (fun i => (f i.val).norm)).trans_eq (law.const _))

theorem avg_dist (hL : 0 < L) (f : ∀ i, UnitVector T (F i)) (g : ∀ i, UnitVector T (G i))
    (d : ∀ i < L, rootNorm T (F i - G i) ≤ ε) :
    rootNorm T (avg T L F - avg T L G) ≤ ε := by
  have law := equalLaw_law hL
  rw [avg,avg,←mix_sub]
  exact (rootNorm_mix_le T law (fun i => (f i.val).finite.sub (g i.val).finite)).trans
    ((wgt_mono law.nn (fun i => d i.val i.isLt)).trans_eq (law.const _))

theorem avg_shift (hL : 0 < L) (f : ∀ i, UnitVector T (F i)) (k : ℕ) :
    rootNorm T (avg T L (fun i => F (i+k)) - avg T L F) ≤ 2*k/(L:ℝ) := by
  have eq : (∑ i ∈ Finset.range L, F (i+k)) - ∑ i ∈ Finset.range L, F i =
      (∑ i ∈ Finset.range k, F (i+L)) - ∑ i ∈ Finset.range k, F i := by
    have h := Finset.sum_range_add F L k
    rw [Nat.add_comm L k,Finset.sum_range_add] at h
    simp only [Nat.add_comm k,Nat.add_comm L] at h
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using h)
  rw [avg_sum,avg_sum,←smul_sub,eq,rootNorm_smul,abs_of_nonneg (by positivity),div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have sm (n : ℕ) : rootNorm T (∑ i ∈ Finset.range k, F (i+n)) ≤ k :=
    (rootNorm_sum_le T _ (fun i => (f (i+n)).finite)).trans
      ((Finset.sum_le_sum (fun i _ => (f (i+n)).norm)).trans_eq (by simp))
  have e := sm 0
  simp only [Nat.add_zero] at e
  exact (rootNorm_sub_le T (finiteVec_sum T _ (fun i => (f (i+L)).finite))
    (finiteVec_sum T _ (fun i => (f i).finite))).trans ((add_le_add (sm L) e).trans_eq (two_mul _).symm)

#print axioms avg_shift
end ConcreteF.Windows.Arch

