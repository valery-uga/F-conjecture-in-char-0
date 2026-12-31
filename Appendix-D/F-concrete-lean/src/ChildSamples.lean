import RegularRates
import VecClipRecurrence

/-!
# Finite nontrivial returns inside every prescribed window

The common weak-approximation step gives strictly more points than
we need. This leaves room to delete the exceptional parameter −1
before forming multiplicative samples.
-/
open scoped Classical
open ExplicitCurve (E P)
open RationalSections.Localization (PrimeOf)
open ConcreteF.Final ConcreteF.TriEnergy.Signed
open ConcreteF.CRT (Within)
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_fin width)
noncomputable section
namespace ConcreteF.Child
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP
variable {S : Places} {x N : ℕ} {v δ τ β η : ℝ}

def reps (δ τ : ℝ) := ⌈16/(δ*τ^2)⌉₊
def rate (δ τ : ℝ) := δ*τ/4

theorem reps_pos (p : 0 < δ) (t : 0 < τ) : 0 < reps δ τ :=
  Nat.ceil_pos.mpr (by positivity)

theorem returns_bound (p : 0 < δ) (l : δ ≤ 1) (t : 0 < τ) :
    (rate δ τ + (Real.sqrt (reps δ τ:ℝ))⁻¹)^2 / τ^2 ≤ δ := by
  have nr : (0:ℝ) < reps δ τ := Nat.cast_pos.mpr (reps_pos p t)
  have c : 16/(δ*τ^2) ≤ (reps δ τ:ℝ) := Nat.le_ceil _
  have z : ((Real.sqrt (reps δ τ:ℝ))⁻¹)^2 ≤ δ*τ^2/16 := by
    rw [inv_pow,Real.sq_sqrt nr.le]
    exact (inv_anti₀ (by positivity) c).trans_eq (inv_div _ _)
  have e : (rate δ τ)^2 ≤ δ*τ^2/16 := by
    unfold rate
    linarith only [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.le l) (sq_nonneg τ)]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < τ^2)]
  linarith only [e,z,sq_nonneg (rate δ τ - (Real.sqrt (reps δ τ:ℝ))⁻¹),mul_pos p (sq_pos_of_pos t)]

theorem samples_cap (x : ℕ) : ∀ p : PrimeOf Ground, Sum.inr p ∈ sites x →
    Ideal.absNorm p.asIdeal ≤ P x :=
  fun p h => ((sites_fin x p).mp h).trans (P.grows _)

theorem samples_width (big : primeP ≤ x) : (P x:ℝ)⁻¹ ≤ width x := by
  have h := Windows.Regular.p100 big
  have l : 10*x^6 ≤ P x :=
    (Nat.mul_le_mul_right (x^6) (by omega : 10 ≤ x)).trans
      ((pow_succ' x 6).symm.le.trans (Row.Sc.pow_le_P h (by decide)))
  have m : (10:ℝ)*(x:ℝ)^6 ≤ P x := by exact_mod_cast l
  exact (inv_anti₀ (by positivity) m).trans_eq (by rw [width,mul_inv]; ring)

theorem samples_shrink (big : primeP ≤ x) (le : JointWindow.steps β τ η ≤ x) :
    (P (E x):ℝ)⁻¹ ≤ JointWindow.shrink β τ η (width x) := by
  have h := Windows.Regular.p100 big
  have e := Within.start (t:=x) (by omega : 2 ≤ x) (le_refl x)
  have m := (e.weaken (by omega : 4 ≤ x)).mul
    ((e.weaken (by omega : 2 ≤ x)).pow (e.weaken le))
  have n := (e.weaken (by omega : 10 ≤ x)).mul (e.pow (e.weaken (by omega : 6 ≤ x)))
  have b : 4*2^JointWindow.steps β τ η*(10*x^6) ≤ P (E x) :=
    ((m.mul n).pay (by omega)).trans (P.grows _)
  have c : (4:ℝ)*2^JointWindow.steps β τ η*(10*(x:ℝ)^6) ≤ P (E x) := by exact_mod_cast b
  exact (inv_anti₀ (by positivity) c).trans_eq (by
    unfold JointWindow.shrink JointWindow.inner width; rw [mul_inv,mul_inv]; ring)

theorem samples_raw (big : primeP ≤ x)
    (cap : ∀ p : PrimeOf Ground, Sum.inr p ∈ S → Ideal.absNorm p.asIdeal ≤ P x)
    (bound : (P x:ℝ)⁻¹ ≤ v) (few : N ≤ P x) :
    ∃ a : Fin N → Ground, Function.Injective a ∧
      ∀ i, a i ≠ -1 ∧ a i ∈ addWin S v (E x) := by
  have pos : 0 < P x := primeP_prime.pos.trans_le (big.trans (P.grows _))
  let A := addWin S (P x:ℝ)⁻¹ (E x)
  have many : P x < A.card := many_shifts big pos le_rfl S cap
  have h : N ≤ (A.erase (-1)).card := by
    by_cases mem : -1 ∈ A
    · have e := Finset.card_erase_add_one mem; omega
    rw [Finset.erase_eq_of_notMem mem]; omega
  have g := h.trans (Fintype.card_coe _).symm.le
  let f := (Fin.castLEEmb g).trans (Fintype.equivFin (↥(A.erase (-1)))).symm.toEmbedding
  refine ⟨fun i => (f i).val,Subtype.val_injective.comp f.injective,fun i => ?_⟩
  obtain ⟨ne,inA⟩ := Finset.mem_erase.mp (f i).property
  obtain ⟨sm,near⟩ := mem_addWin.mp inA
  exact ⟨ne,mem_addWin.mpr ⟨sm,fun s hs => (near s hs).trans bound⟩⟩

theorem samples_add (big : primeP ≤ x)
    (cap : ∀ p : PrimeOf Ground, Sum.inr p ∈ S → Ideal.absNorm p.asIdeal ≤ P x)
    (width : (P x:ℝ)⁻¹ ≤ v) (few : N ≤ P x) :
    ∃ a : Fin N → Ground, Function.Injective a ∧ ∀ i, a i ∈ addWin S v (E x+1) := by
  obtain ⟨a,inj,mem⟩ := samples_raw big cap width few
  refine ⟨a,inj,fun i => ?_⟩
  obtain ⟨sm,near⟩ := mem_addWin.mp (mem i).2
  exact mem_addWin.mpr ⟨opSet_mono _ (Nat.le_succ _) sm,near⟩

theorem samples_mul (big : primeP ≤ x)
    (cap : ∀ p : PrimeOf Ground, Sum.inr p ∈ S → Ideal.absNorm p.asIdeal ≤ P x)
    (width : (P x:ℝ)⁻¹ ≤ v) (few : N ≤ P x) :
    ∃ a : Fin N → Groundˣ, Function.Injective a ∧ ∀ i, a i ∈ allMul S v (E x+1) := by
  obtain ⟨a,inj,mem⟩ := samples_raw big cap width few
  have nz (i) : a i + 1 ≠ 0 := fun e => (mem i).1 (eq_neg_of_add_eq_zero_left e)
  let f (i) := Units.mk0 (a i+1) (nz i)
  refine ⟨f,fun i j eq => inj (add_right_cancel (congrArg Units.val eq)),fun i => ?_⟩
  obtain ⟨sm,near⟩ := mem_addWin.mp (mem i).2
  rw [JointWindow.atMul]
  simp only [f,Units.val_mk0,add_sub_cancel_right,map_add,map_one]
  exact ⟨opSet_add sm (opSet_one _ _),near⟩

#print axioms samples_add
#print axioms samples_mul
#print axioms returns_bound
#print axioms samples_shrink
end ConcreteF.Child
