import TwoCenter
import SignedCutSkip

/-!
# The additive and multiplicative tests for two nearby centers

Note J, section on composing windows. Work at every chosen place,
with one sequence of finite scalar windows. All ratios needed at
an averaging stage are in the original multiplicative window.
-/
open scoped Classical
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open RationalSections.Localization (placeNorm)
noncomputable section
namespace ConcreteF.JointWindow
set_option maxHeartbeats 830000
set_option maxRecDepth 3500

structure Pair (U : Ground → Posn Ground) (D D' : Groundˣ → Posn Ground) : Prop where
  zero : U 0 = 1
  add : ∀ s t, U (s+t) = U s * U t
  conj : ∀ r : Groundˣ, ∀ s, D' r * U s * (D' r)⁻¹ = U ((r:Ground)*s)
  ratio : ∀ (r : Groundˣ) (s : Ground), (r:Ground) = (s+1)⁻¹ → (D r)⁻¹ * D' r = U s

variable {S : Places} {v : ℝ} {d J j : ℕ}
    {U : Ground → Posn Ground} {D D' : Groundˣ → Posn Ground}

def inner (v : ℝ) (J : ℕ) := v/(4*2^J)
def span (v : ℝ) (J j : ℕ) := 2^j*inner v J
def cost (d J : ℕ) := d + 3*J
def pool (S : Places) (v : ℝ) (d J j : ℕ) (U : Ground → Posn Ground) :=
  (addWin S (span v J j) (cost d j)).image U

theorem atMul {r : Groundˣ} :
    r ∈ allMul S v d ↔ RatFunc.C r.val ∈ opSet omegaK d ∧ window S v (r.val-1) := by
  simp only [Signed.allMul,Finset.mem_filter,Signed.multipliers,Signed.scalars,Finset.mem_preimage]

theorem atPool {p : Posn Ground} :
    p ∈ pool S v d J j U ↔ ∃ s : Ground,
      RatFunc.C s ∈ opSet omegaK (cost d j) ∧ window S (span v J j) s ∧ U s = p := by
  simp only [pool,Finset.mem_image,mem_addWin,and_assoc]

theorem inner_pos (hv : 0 < v) (J : ℕ) : 0 < inner v J := by
  unfold inner
  positivity

theorem span_low (hv : 0 < v) (J j : ℕ) : inner v J ≤ span v J j :=
  le_mul_of_one_le_left (inner_pos hv J).le (one_le_pow₀ (by norm_num))

theorem span_hi (hv : 0 < v) (hj : j ≤ J) : span v J j ≤ v/4 := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
  exact (mul_le_mul_of_nonneg_right h (inner_pos hv J).le).trans_eq
    (by unfold inner; field_simp)

theorem span_step (v : ℝ) (J j : ℕ) : span v J (j+1) = 2*span v J j := by
  unfold span; rw [pow_succ]; ring

theorem inner_le (hv : 0 < v) (J : ℕ) : inner v J ≤ v :=
  (span_low hv J J).trans ((span_hi hv le_rfl).trans (by linarith))

theorem small_test (hv : 0 < v) (J j : ℕ) :
    (addWin S (inner v J) d).image U ⊆ pool S v d J j U := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨m,w⟩ := mem_addWin.mp hx
  exact atPool.mpr ⟨x,opSet_mono _ (Nat.le_add_right _ _) m,
    fun a h => (w a h).trans (span_low hv J j),rfl⟩

theorem small_mult (hv : 0 < v) (J j : ℕ) :
    allMul S (inner v J) d ⊆ allMul S v (cost d j+2) := by
  intro r hr
  obtain ⟨m,w⟩ := atMul.mp hr
  exact atMul.mpr ⟨opSet_mono _ (by unfold cost; omega) m,
    fun a h => (w a h).trans (inner_le hv J)⟩

theorem pool_one (p : Pair U D D') (hv : 0 < v) (S : Places) (d J j : ℕ) :
    1 ∈ pool S v d J j U := by
  refine atPool.mpr ⟨0,by rw [map_zero]; exact opSet_zero _ _,?_,p.zero⟩
  intro a _
  rw [map_zero]
  exact ((inner_pos hv J).trans_le (span_low hv J j)).le

theorem pool_add (p : Pair U D D') {s t : Posn Ground}
    (hs : s ∈ pool S v d J j U) (ht : t ∈ pool S v d J j U) :
    s*t ∈ pool S v d J (j+1) U := by
  obtain ⟨x,hx,w,rfl⟩ := atPool.mp hs
  obtain ⟨y,hy,z,rfl⟩ := atPool.mp ht
  refine atPool.mpr ⟨x+y,?_,?_,p.add _ _⟩
  · rw [map_add]
    exact opSet_mono _ (by unfold cost; omega) (opSet_add hx hy)
  intro a h
  rw [span_step,two_mul]
  exact ((placeNorm a).add_le _ _).trans (add_le_add (w a h) (z a h))

theorem pool_conj (p : Pair U D D') (hv : v ≤ 1) {r : Groundˣ}
    (hr : r ∈ allMul S v (cost d j+2)) {t : Posn Ground} (ht : t ∈ pool S v d J j U) :
    D' r * t * (D' r)⁻¹ ∈ pool S v d J (j+1) U := by
  obtain ⟨x,hx,w,rfl⟩ := atPool.mp ht
  obtain ⟨mr,mw⟩ := atMul.mp hr
  refine atPool.mpr ⟨(r:Ground)*x,?_,?_,(p.conj _ _).symm⟩
  · rw [map_mul]
    exact opSet_mono _ (by unfold cost; omega) (opSet_mul mr (opSet_mono _ (by omega) hx))
  intro a h
  have b : placeNorm a (r:Ground) ≤ 2 := by
    have g := (placeNorm a).add_le ((r:Ground)-1) 1
    rw [sub_add_cancel,map_one] at g
    linarith only [g,mw a h,hv]
  rw [span_step,map_mul]
  exact mul_le_mul b (w a h) ((placeNorm a).nonneg _) (by norm_num)

theorem pool_ratio (p : Pair U D D') (hs : S.Nonempty) (hv : 0 < v) (hi : v ≤ 1)
    (hj : j ≤ J) {t : Posn Ground} (ht : t ∈ pool S v d J j U) :
    ∃ r ∈ allMul S v (cost d j+2), (D r)⁻¹ * D' r = t := by
  obtain ⟨x,hx,w,rfl⟩ := atPool.mp ht
  have lo (a) (h : a ∈ S) : 1/2 ≤ placeNorm a (x+1) := by
    have t := (placeNorm a).add_le (x+1) (-x)
    rw [show x+1+ -x = 1 by ring,map_one,AbsoluteValue.map_neg] at t
    linarith only [hi,t,w a h,span_hi hv hj]
  have nz : x+1 ≠ 0 := by
    obtain ⟨a,ha⟩ := hs
    intro e
    have h := lo a ha
    rw [e,map_zero] at h
    norm_num at h
  let r := Units.mk0 (x+1)⁻¹ (inv_ne_zero nz)
  refine ⟨r,atMul.mpr ⟨?_,?_⟩,p.ratio _ x rfl⟩
  · change RatFunc.C ((x+1)⁻¹) ∈ _
    rw [map_inv₀,map_add,map_one]
    exact opSet_inv (opSet_add hx (opSet_one _ _))
  intro a ha
  change placeNorm a ((x+1)⁻¹-1) ≤ _
  have e : (x+1)⁻¹-1 = -x/(x+1) := by field_simp; ring
  rw [e,map_div₀,AbsoluteValue.map_neg,div_le_iff₀ (by linarith only [lo a ha] : 0 < placeNorm a (x+1))]
  linarith only [w a ha,span_hi hv hj,hv,mul_le_mul_of_nonneg_left (lo a ha) hv.le]

#print axioms pool_add
#print axioms pool_conj
#print axioms pool_ratio
end ConcreteF.JointWindow
