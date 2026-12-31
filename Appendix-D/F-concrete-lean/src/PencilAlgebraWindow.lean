import PencilAlgebraBasis
import SignedCutSkip
import VecBasicNorm

/-!
# Quantitative transfer from two shifts and a dilation to all requested sides

The radius is chosen before the list of multipliers is known. The two
basis coefficients for every line of depth d have expression depth at
most d+4. A single bound at all places works for all these coefficients.
Two further levels beyond the requested scalar depth suffice for every
factor. A sum of three movement estimates transfers the drift bound.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.CRT
open ConcreteF.SecondChart (Bdd det)
open ConcreteF.TriEnergy.Signed
open RationalSections.Localization (placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Pencil
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400
set_option exponentiation.threshold 2048
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {u v w z : Ground × Ground} {d D n x : ℕ}
    {S : Places} {ε η : ℝ} {s : Ground} {r : Groundˣ}

def shrink (d : ℕ) (ε : ℝ) := ε / ((scalarBound (d+5):ℝ)+1)

theorem shrink_pos (d : ℕ) (eps : 0 < ε) : 0 < shrink d ε := by
  unfold shrink
  positivity

theorem shrink_le (d : ℕ) (eps : 0 ≤ ε) : shrink d ε ≤ ε :=
  div_le_self eps (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem shrink_paid (big : primeP ≤ d) (cap : d+5 ≤ x)
    (pos : 0 < n) (bin : n ≤ x) (eps : (n:ℝ)⁻¹ ≤ ε) :
    (ExplicitCurve.E x:ℝ)⁻¹ ≤ shrink d ε := by
  have bd := precision_le (big.trans (Nat.le_add_right _ _)) cap bin
  have le : ((scalarBound (d+5):ℝ)+1)*n ≤ ExplicitCurve.E x := by exact_mod_cast bd
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr pos
  refine (inv_anti₀ (by positivity) le).trans ?_
  rw [mul_inv,mul_comm,shrink,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right eps (by positivity)

theorem allMul_iff : r ∈ allMul S ε D ↔
    RatFunc.C r.val ∈ opSet omegaK D ∧ window S ε (r.val-1) := by
  rw [allMul,Finset.mem_filter,multipliers,Finset.mem_preimage,scalars,Finset.mem_preimage]

theorem add_enlarge {e : ℕ} (le : D ≤ e) :
    addWin S ε D ⊆ addWin S ε e := by
  intro a ha
  exact mem_addWin.mpr ⟨opSet_mono _ le (mem_addWin.mp ha).1,(mem_addWin.mp ha).2⟩

theorem adjust_mul (eps : 0 ≤ ε) (hr : r ∈ allMul S (shrink d ε) D) :
    r ∈ allMul S ε (D+2) ∧ 1-r.val ∈ addWin S (shrink d ε) (D+1) := by
  obtain ⟨small,close⟩ := allMul_iff.mp hr
  refine ⟨allMul_iff.mpr ⟨opSet_mono _ (Nat.le_add_right _ _) small,
    fun a ha => (close a ha).trans (shrink_le _ eps)⟩,mem_addWin.mpr ⟨?_,?_⟩⟩
  · rw [map_sub,map_one]
    exact opSet_sub (opSet_one _ _) small
  intro a ha
  rw [map_sub_rev]
  exact close a ha

theorem shift_parameter (big : primeP ≤ d) (room : d+5 ≤ D) {a : Ground}
    (cost : RatFunc.C a ∈ opSet omegaK (d+4))
    (hs : s ∈ addWin S (shrink d ε) D) : s*a ∈ addWin S ε (D+1) := by
  obtain ⟨small,close⟩ := mem_addWin.mp hs
  have cap := opSet_mono _ (Nat.le_succ _) cost
  refine mem_addWin.mpr ⟨?_,?_⟩
  · rw [map_mul]
    exact opSet_mul small (opSet_mono _ room cap)
  intro i hi
  have bound := ground_at (big.trans (Nat.le_add_right d 5)) cap i
  have one : 0 < ((scalarBound (d+5):ℝ)+1) := by positivity
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left (bound.trans (le_add_of_nonneg_right zero_le_one))
    ((placeNorm i).nonneg s)).trans ((le_div_iff₀ one).mp (close i hi))

theorem shift_parameters (big : primeP ≤ d) (room : d+5 ≤ D)
    (ne : det u v w ≠ 0) (hu : Bdd omegaK d u) (hv : Bdd omegaK d v)
    (hw : Bdd omegaK d w) (hz : Bdd omegaK d z)
    (hs : s ∈ addWin S (shrink d ε) D) :
    ∃ a ∈ addWin S ε (D+1), ∃ b ∈ addWin S ε (D+1),
      rowShift z.2 z.1 s = delta u v a * delta u w b := by
  have target := hz.mono (Nat.le_succ _)
  exact ⟨_,shift_parameter big room (leftCoeff_mem hu hv hw target) hs,
         _,shift_parameter big room (rightCoeff_mem hu hv hw target) hs,solve_shift ne z s⟩

theorem dilation_parameters (big : primeP ≤ d) (room : d+5 ≤ D)
    (ne : det u v w ≠ 0) (hu : Bdd omegaK d u) (hv : Bdd omegaK d v)
    (hw : Bdd omegaK d w) (hz : Bdd omegaK d z) (eps : 0 ≤ ε)
    (hr : r ∈ allMul S (shrink d ε) D) :
    r ∈ allMul S ε (D+2) ∧
    ∃ a ∈ addWin S ε (D+2), ∃ b ∈ addWin S ε (D+2),
      rowOp z.2 z.1 r = delta u v a * delta u w b * rowOp u.2 u.1 r := by
  obtain ⟨mem,small⟩ := adjust_mul eps hr
  have more := room.trans (Nat.le_succ _)
  have target := sub_mem hz hu
  exact ⟨mem,_,shift_parameter big more (leftCoeff_mem hu hv hw target) small,
         _,shift_parameter big more (rightCoeff_mem hu hv hw target) small,solve_dilation ne z r⟩

variable {T : Table Ground} {f : T.Point → ℝ}

theorem product_drift (hf : FiniteVec T f) {g h : Posn Ground} {a b : ℝ}
    (hg : rootNorm T (shift T g f-f) ≤ a) (hh : rootNorm T (shift T h f-f) ≤ b) :
    rootNorm T (shift T (g*h) f-f) ≤ a+b := by
  rw [shift_mul]
  refine (rootNorm_triangle T ((hf.shift _).shift _) (hf.shift g) hf).trans ?_
  rw [rootNorm_shift_sub,add_comm a]
  exact add_le_add hh hg

theorem transfer (big : primeP ≤ d) (room : d+5 ≤ D) (ne : det u v w ≠ 0)
    (hu : Bdd omegaK d u) (hv : Bdd omegaK d v) (hw : Bdd omegaK d w)
    (hz : Bdd omegaK d z) (eps : 0 ≤ ε) (nonneg : 0 ≤ η)
    (hf : FiniteVec T f)
    (dilate : ∀ r ∈ allMul S ε (D+2), rootNorm T (shift T (rowOp u.2 u.1 r) f-f) ≤ η/3)
    (left : ∀ s ∈ addWin S ε (D+2), rootNorm T (shift T (delta u v s) f-f) ≤ η/3)
    (right : ∀ s ∈ addWin S ε (D+2), rootNorm T (shift T (delta u w s) f-f) ≤ η/3) :
    (∀ s ∈ addWin S (shrink d ε) D, rootNorm T (shift T (rowShift z.2 z.1 s) f-f) ≤ η) ∧
    (∀ r ∈ allMul S (shrink d ε) D, rootNorm T (shift T (rowOp z.2 z.1 r) f-f) ≤ η) := by
  constructor
  · intro s hs
    obtain ⟨a,ha,b,hb,eq⟩ := shift_parameters big room ne hu hv hw hz hs
    rw [eq]
    exact (product_drift hf (left a (add_enlarge (Nat.le_succ _) ha))
      (right b (add_enlarge (Nat.le_succ _) hb))).trans (by linarith only [nonneg])
  intro r hr
  obtain ⟨mem,a,ha,b,hb,eq⟩ := dilation_parameters big room ne hu hv hw hz eps hr
  rw [eq]
  exact (product_drift hf (product_drift hf (left a ha) (right b hb))
    (dilate r mem)).trans_eq (by ring)

#print axioms shrink_paid
#print axioms shift_parameters
#print axioms dilation_parameters
#print axioms transfer
end ConcreteF.TriEnergy.Pencil
