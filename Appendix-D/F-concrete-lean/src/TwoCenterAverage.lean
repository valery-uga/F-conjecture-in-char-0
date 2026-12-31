import TwoCenterRatio
import VecBasicProjection

/-!
# A translation average with small motion around the second center

At stage j take all scalar expressions of depth d+7j. The next depth
contains the needed sums and conjugated translations. Minimizing over
these nested convex hulls gives simultaneous control of the selected
average under translations and under all requested dilations.
-/

open scoped Classical
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Common
noncomputable section
namespace ConcreteF.TwoCenter

theorem slow_step (F : ℕ → ℝ) (hn : ∀ i, 0 ≤ F i) (hs : F 0 ≤ 1)
    {e : ℝ} {J : ℕ} (pay : 1 < (J:ℝ)*e^2) :
    ∃ j < J, F j ≤ F (j+1)+e^2 := by
  by_contra! drop
  have all (j : ℕ) (hj : j ≤ J) : F j + j*e^2 ≤ 1 := by
    induction j with
    | zero => simpa using hs
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [ih (by omega),drop j hj]
  linarith only [all J le_rfl, pay, hn J]

variable {k : Type*} [Field k] (T : Table k)
    {b z y g : T.Point → ℝ} {e : ℝ}

theorem projected_move (he : 0 < e) (he1 : e ≤ 1)
    (hb : FiniteVec T b) (hz : FiniteVec T z) (hy : FiniteVec T y)
    (bb : rootNorm T b ≤ 1) (p : Posn k)
    (base : sqNorm T (b-z) ≤ sqNorm T b - sqNorm T z)
    (other : sqNorm T (y-z) ≤ sqNorm T y - sqNorm T z)
    (drop : sqNorm T b ≤ sqNorm T z + e^2)
    (near : rootNorm T (shift T p b-y) ≤ e^2) :
    rootNorm T (shift T p b-b) ≤ 4*e := by
  have pb := hb.shift p
  have eq : e^2 ≤ e := by nlinarith
  have bz : rootNorm T (z-b) ≤ e := by
    rw [rootNorm_sub_comm]
    exact Real.sqrt_le_iff.mpr ⟨he.le,by linarith only [base,drop]⟩
  have size : rootNorm T y ≤ rootNorm T b + e^2 := by
    have v := rootNorm_add_le T pb (hy.sub pb)
    rw [add_sub_cancel,rootNorm_sub_comm,rootNorm_shift] at v
    exact v.trans (add_le_add le_rfl near)
  have sq := pow_le_pow_left₀ (rootNorm_nn T y) size 2
  rw [rootNorm_sq,add_sq,rootNorm_sq] at sq
  have yz : rootNorm T (y-z) ≤ 2*e := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    linarith only [other,drop,sq,mul_le_mul_of_nonneg_right bb (sq_nonneg e),
      pow_le_pow_left₀ (sq_nonneg e) eq 2]
  linarith only [rootNorm_triangle T pb hy hb,rootNorm_triangle T hy hz hb,near,bz,yz,eq]

variable {w : k} {h x : RatFunc k} {d : ℕ}

theorem moving_average (w : k) (h x : RatFunc k) (a J : ℕ)
    (hg : FiniteVec T g) (bg : rootNorm T g ≤ 1)
    (he : 0 < e) (he1 : e ≤ 1) (pay : 1 < (J:ℝ)*e^2)
    (dg : ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w (a+7*J) →
      rootNorm T (shift T (dilation x r) g-g) ≤ e^2) :
    ∃ d, a ≤ d ∧ d+6 ≤ a+7*J ∧
      ∃ q : ↥(shifts w d h) → ℝ, IsLaw q ∧
        let b := avgShift T q Subtype.val g
        (∀ s ∈ shifts w d h, rootNorm T (shift T s b-b) ≤ 4*e) ∧
        ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w (d+6) →
          rootNorm T (shift T (dilation x r) b-b) ≤ 4*e := by
  choose p law least using fun n => make_minimum T (shifts_one w n h) hg
  let B (n : ℕ) := avgShift T (p n) Subtype.val g
  have fin (n) : FiniteVec T (B n) := finiteVec_avgShift T _ _ hg
  have bound (n) : rootNorm T (B n) ≤ 1 :=
    (rootNorm_mix_shift_le T (law n) Subtype.val hg).trans bg
  obtain ⟨j,hj,drop⟩ := slow_step (fun j => sqNorm T (B (a+7*j)))
    (fun _ => sqNorm_nn T _) (by rw [← rootNorm_sq]; exact pow_le_one₀ (rootNorm_nn T _) (bound _)) pay
  let d := a+7*j
  have cap : d+6 ≤ a+7*J := by unfold d; omega
  refine ⟨d,Nat.le_add_right _ _,cap,p d,law d,?_⟩
  let S := shifts w d h
  let z := B (d+7)
  have proj : Minimum T (shifts w (d+7) h) g z := least (d+7)
  have inz : S ⊆ shifts w (d+7) h := shifts_mono (by omega)
  have base := proj.project (law d) Subtype.val (fun i => inz i.property)
  have step : sqNorm T (B d) ≤ sqNorm T z + e^2 := by
    simpa only [z,d,mul_add,mul_one,add_assoc] using drop
  have hb := fin d
  have hz : FiniteVec T z := fin _
  constructor
  · intro s hs
    have m : sqNorm T (shift T s (B d)-z) ≤ sqNorm T (shift T s (B d)) - sqNorm T z := by
      unfold B
      rw [shift_avg]
      exact proj.project (law d) _ (fun i => shifts_add hs i.property)
    apply projected_move T he he1 hb hz (hb.shift s) (bound _) s base m step
    rw [sub_self,rootNorm_zero]
    exact sq_nonneg _
  · intro r hr
    let q := fun i : ↥S => dilation x r * i.val * (dilation x r)⁻¹
    have ok (i) : q i ∈ shifts w (d+7) h := shifts_conj hr i.property
    have y := finiteVec_avgShift T (p d) q hg
    have m := proj.project (law d) q ok
    exact projected_move T he he1 hb hz y (bound _) _ base m step
      ((conjugate_error T (law d) Subtype.val hg _).trans (dg r (opSet_mono _ cap hr)))

#print axioms moving_average
end ConcreteF.TwoCenter
