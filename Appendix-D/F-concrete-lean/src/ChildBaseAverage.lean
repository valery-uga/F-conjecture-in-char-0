import ChildMotion
import TwoCenterAverage
/-! # A common average for two centers on the base -/
open scoped Classical
open ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.TriEnergy.Common
open ConcreteF.TwoCenter (scalar_edge slow_step projected_move)
open RationalSections.LabelHeight (sub sub_comp sub_var sub_const)
noncomputable section
namespace ConcreteF.Child.Witness
variable {k : Type*} [Field k] {w : k} {d : ℕ}

set_option Elab.async false
theorem shift_motion (s : k) : baseShift s = motion 1 s 1 0 := by
  ext1 R
  simp

theorem unit_motion (a : kˣ) (b : k) : onUnit a b 1 = 1 := by
  apply Units.ext
  simp

theorem conj (r : kˣ) (s : k) :
    base 0 r * baseShift s * (base 0 r)⁻¹ = baseShift ((r:k)*s) := by
  rw [mul_inv_eq_iff_eq_mul,shift_motion,shift_motion]
  unfold base
  rw [motion_mul,motion_mul]
  simp only [unit_motion,Units.val_one,map_zero,add_zero,zero_add,mul_zero,mul_one,one_mul,
    Units.val_inv_eq_inv_val,inv_mul_cancel_left₀ r.ne_zero]

theorem centers (r : kˣ) (c s : k) (hr : (r:k) = (c+s+1)⁻¹) :
    (base 1 r)⁻¹ * base 0 r = baseShift c * baseShift s := by
  rw [← baseShift_add,← base_inv]
  ext1 R
  simp only [Equiv.Perm.mul_apply,base_apply,baseShift_apply,sub_comp,inv_inv,
    inv_mul_cancel,Units.val_inv_eq_inv_val,mul_zero,add_zero,mul_one]
  have p := r.ne_zero
  have e : (r:k)⁻¹ = c+s+1 := by rw [hr,inv_inv]
  have t : (r:k)⁻¹ * (1-r.val) = c+s := by rw [mul_sub,mul_one,inv_mul_cancel₀ p,e]; ring
  rw [t]

theorem split_base (c : k) (r : kˣ) :
    base c r = baseShift (c*((r:k)-1)) * base 0 r := by
  ext1 R
  simp only [Equiv.Perm.mul_apply,base_apply,baseShift_apply,sub_comp,
    Units.val_inv_eq_inv_val,mul_one,mul_zero,add_zero]
  congr 2
  have p := r.ne_zero
  field_simp

def shifts (w : k) (d : ℕ)  :=
  (Row.scalars w d).image baseShift

theorem shifts_one (w : k) (d : ℕ)  : 1 ∈ shifts w d := by
  refine Finset.mem_image.mpr ⟨0,Row.scalar_zero _ _,?_⟩
  ext1 z
  simp [baseShift]

theorem shifts_mem  {m : Posn k} :
    m ∈ shifts w d ↔ ∃ s : k, RatFunc.C s ∈ opSet w d ∧ baseShift s = m := by
  simp only [shifts,Finset.mem_image,Row.scalar_iff]

theorem shifts_mono  {a : ℕ} (ha : d ≤ a) :
    shifts w d ⊆ shifts w a :=
  Finset.image_mono baseShift (Row.scalar_mono w ha)

theorem shifts_add  {m n : Posn k}
    (hm : m ∈ shifts w d) (hn : n ∈ shifts w d) :
    m*n ∈ shifts w (d+7) := by
  obtain ⟨s,hs,rfl⟩ := shifts_mem.mp hm
  obtain ⟨t,ht,rfl⟩ := shifts_mem.mp hn
  exact shifts_mem.mpr ⟨s+t, by rw [map_add]; exact opSet_mono _ (by omega) (opSet_add hs ht),
    baseShift_add _ _⟩

theorem shifts_conj  {r : kˣ} {m : Posn k}
    (hr : RatFunc.C (r:k) ∈ opSet w (d+6)) (hm : m ∈ shifts w d) :
    base 0 r * m * (base 0 r)⁻¹ ∈ shifts w (d+7) := by
  obtain ⟨s,hs,rfl⟩ := shifts_mem.mp hm
  exact shifts_mem.mpr ⟨(r:k)*s, by rw [map_mul]; exact opSet_mul hr (opSet_mono _ (by omega) hs),
    (conj _ _).symm⟩


theorem ratios [CharZero k] (w : k) (d : ℕ) :
    ∃ (c : k) (r : ↥(shifts w d) → kˣ),
      (∀ i, RatFunc.C (r i : k) ∈ opSet w (d+6)) ∧
      ∀ i, (base 1 (r i))⁻¹ * base 0 (r i) = baseShift c * i.val := by
  obtain ⟨a,ha,hn⟩ := scalar_edge w d
  let c := 0-((a+1)+1)
  have hc : RatFunc.C c ∈ opSet w (d+3) := by
    simp only [c,map_sub,map_add,map_zero,map_one]
    exact opSet_sub (opSet_zero _ _) (opSet_add
      (opSet_add (Row.scalar_iff.mp ha) (opSet_one _ _)) (opSet_one _ _))
  choose s small eq using fun i : ↥(shifts w d) => shifts_mem.mp i.property
  have nz (i) : c+s i+1 ≠ 0 := by
    intro e
    have h : s i = a+1 := by dsimp only [c] at e; linear_combination e
    exact hn (h ▸ Row.scalar_iff.mpr (small i))
  let r (i) := Units.mk0 ((c+s i+1)⁻¹) (inv_ne_zero (nz i))
  refine ⟨c,r,fun i => ?_,fun i => ?_⟩
  · simp only [r,Units.val_mk0,map_inv₀,map_add,map_one]
    exact opSet_inv (opSet_add (opSet_add hc (opSet_mono _ (by omega) (small i))) (opSet_one _ _))
  · exact (centers (r i) c (s i) rfl).trans (by rw [eq i])


variable (T : Table k) {g : T.Point → ℝ} {e : ℝ}

set_option maxHeartbeats 700000 in
theorem moving_average (w : k) (a J : ℕ)
    (hg : FiniteVec T g) (bg : rootNorm T g ≤ 1)
    (he : 0 < e) (he1 : e ≤ 1) (pay : 1 < (J:ℝ)*e^2)
    (dg : ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w (a+7*J) →
      rootNorm T (shift T (base 0 r) g-g) ≤ e^2) :
    ∃ d, a ≤ d ∧ d+6 ≤ a+7*J ∧
      ∃ q : ↥(shifts w d) → ℝ, IsLaw q ∧
        let b := avgShift T q Subtype.val g
        (∀ s ∈ shifts w d, rootNorm T (shift T s b-b) ≤ 4*e) ∧
        ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w (d+6) →
          rootNorm T (shift T (base 0 r) b-b) ≤ 4*e := by
  choose p law least using fun n => make_minimum T (shifts_one w n) hg
  let B (n : ℕ) := avgShift T (p n) Subtype.val g
  have fin (n) : FiniteVec T (B n) := finiteVec_avgShift T _ _ hg
  have bound (n) : rootNorm T (B n) ≤ 1 :=
    (rootNorm_mix_shift_le T (law n) Subtype.val hg).trans bg
  obtain ⟨j,hj,drop⟩ := slow_step (fun j => sqNorm T (B (a+7*j)))
    (fun _ => sqNorm_nn T _) (by rw [← rootNorm_sq]; exact pow_le_one₀ (rootNorm_nn T _) (bound _)) pay
  let d := a+7*j
  have cap : d+6 ≤ a+7*J := by unfold d; omega
  refine ⟨d,Nat.le_add_right _ _,cap,p d,law d,?_⟩
  let S := shifts w d
  let z := B (d+7)
  have proj : Minimum T (shifts w (d+7)) g z := least (d+7)
  have inz : S ⊆ shifts w (d+7) := shifts_mono (by omega)
  have bs := proj.project (law d) Subtype.val (fun i => inz i.property)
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
    apply projected_move T he he1 hb hz (hb.shift s) (bound _) s bs m step
    rw [sub_self,rootNorm_zero]
    exact sq_nonneg _
  · intro r hr
    let q := fun i : ↥S => base 0 r * i.val * (base 0 r)⁻¹
    have ok (i) : q i ∈ shifts w (d+7) := shifts_conj hr i.property
    have y := finiteVec_avgShift T (p d) q hg
    have m := proj.project (law d) q ok
    exact projected_move T he he1 hb hz y (bound _) _ bs m step
      ((conjugate_error T (law d) Subtype.val hg _).trans (dg r (opSet_mono _ cap hr)))


#print axioms moving_average
#print axioms ratios
end ConcreteF.Child.Witness
