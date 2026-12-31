import ChildBaseAverage
import TwoCenterCost
import VecClipTwo
import VecClipDisjoint

/-! # Combining the two ray witnesses at arbitrary base centers -/
open scoped Classical
open ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Final
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Child.Witness
variable {k : Type*} [Field k] (T : Table k)
    {w : k} {f g : T.Point → ℝ} {b u d : ℕ}

theorem carried (m h : Posn k) (a : T.Point → ℝ) :
    rootNorm T (shift T (m*h*m⁻¹) (shift T m a) - shift T m a) =
    rootNorm T (shift T h a - a) := by
  rw [← shift_mul,inv_mul_cancel_right,shift_mul,rootNorm_shift_sub]

theorem cost (hb : 2048 ≤ b) : b+2+7*((b^8)^2+1) ≤ P b := by
  have p : 0 < b := by omega
  have l : b ≤ b^16 := Nat.le_self_pow (by decide) _
  have v := Nat.mul_le_mul_right (b^16) hb
  rw [← pow_succ' b 16,show (16:ℕ)+1 = 17 from rfl] at v
  rw [← pow_mul]
  exact (show b+2+7*(b^16+1) ≤ b^17 by omega).trans
    (Row.Sc.pow_le_P (by omega) (by decide))

theorem numbers (hb : 2048 ≤ b) :
    let e := ((b:ℝ)^8)⁻¹
    0 < e ∧ e ≤ 1 ∧ 1 < (↑((b^8)^2+1:ℕ):ℝ)*e^2 ∧ (P b:ℝ)⁻¹ ≤ e^2 ∧
    8*e ≤ (b:ℝ)⁻¹ := by
  have big : (2048:ℝ) ≤ b := by exact_mod_cast hb
  have p : 0 < (b:ℝ) := by linarith
  have h : (b^8)^2 ≤ P b := by have := cost hb; omega
  have m : 8 ≤ (b:ℝ)^7 :=
    (show (8:ℝ) ≤ b by linarith).trans (le_self_pow₀ (by linarith : (1:ℝ) ≤ b) (by decide))
  dsimp only
  refine ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)),?_,?_,?_⟩
  · push_cast
    field_simp
    linarith
  · rw [inv_pow]
    exact inv_anti₀ (pow_pos (pow_pos p _) _) (by exact_mod_cast h)
  field_simp
  linarith only [m]

structure Ray (w : k) (u : ℕ) (c : k) (f : T.Point → ℝ) : Prop where
  fin : FiniteVec T f
  range : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  norm : rootNorm T f ≤ 1
  drift : ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w u →
    rootNorm T (shift T (base c r) f - f) ≤ (u:ℝ)⁻¹

theorem glue [CharZero k] (m : Posn k)
    (hu : 2048 ≤ u) (ub : u ≤ b) (F : Ray T w (P b) 1 f) (G : Ray T w (P b) 0 g)
    (A : T.Active → Prop)
    (cov : ∀ i, A i → 1/8 ≤ shift T m f (row T T.core i) ∧ 1/8 ≤ shift T m g (row T T.core i)) :
    ∃ v : T.Point → ℝ, FiniteVec T v ∧ (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ rootNorm T v ≤ 1 ∧
      mass T.wt (fun i => A i ∧ v (row T T.core i) < 1/(16*(u:ℝ)^4)) ≤ (u:ℝ)⁻¹/2 ∧
      ∀ (c : k) (r : kˣ), RatFunc.C c ∈ opSet w b → RatFunc.C (r:k) ∈ opSet w b →
        rootNorm T (shift T (m * base c r * m⁻¹) v - v) ≤ (b:ℝ)⁻¹ := by
  let e := ((b:ℝ)^8)⁻¹
  have hb := hu.trans ub
  obtain ⟨ep,es,pay,rate,final⟩ := numbers hb
  obtain ⟨d,lo,cap,q,hq,tr,di⟩ :=
    moving_average T w (b+2) ((b^8)^2+1) G.fin G.norm ep es pay
      (fun r hr => (G.drift r (opSet_mono _ (cost hb) hr)).trans rate)
  let S := shifts w d
  let B := avgShift T q Subtype.val g
  have fin : FiniteVec T B := finiteVec_avgShift T _ _ G.fin
  have nonneg : 0 ≤ B := avgShift_nn T hq _ (fun i => (G.range i).1)
  have upper (i) : B i ≤ 1 := hq.le (f := fun j => shift T j.val g i) (fun _ => (G.range _).2)
  have norm : rootNorm T B ≤ 1 := (rootNorm_mix_shift_le T hq _ G.fin).trans G.norm
  refine ⟨shift T m B,fin.shift _,fun i => ⟨nonneg _,upper _⟩, (rootNorm_shift T _ _).trans_le norm,?_,?_⟩
  · obtain ⟨c,r,hr,rel⟩ := ratios w d
    let s := fun i : ↥S => m*i.val*m⁻¹
    let X := fun i => m*base 1 (r i)*m⁻¹
    let Y := fun i => m*base 0 (r i)*m⁻¹
    have eq (i) : (X i)⁻¹*Y i = (m*baseShift c*m⁻¹)*s i := by
      unfold X Y s
      rw [mul_inv_rev,mul_inv_rev,inv_inv]
      calc
        _ = m*((base 1 (r i))⁻¹*base 0 (r i))*m⁻¹ := by group
        _ = _ := by rw [rel]; group
    have avg : avgShift T q s (shift T m g) = shift T m B :=
      (Common.shift_avg_conj T m q Subtype.val g).symm
    have dt : (P b:ℝ)⁻¹ ≤ 4*e := by
      change (P b:ℝ)⁻¹ ≤ e^2 at rate
      change e ≤ 1 at es
      change 0 < e at ep
      nlinarith
    have du : (2048:ℝ) ≤ u := by exact_mod_cast hu
    have pos : 0 < (u:ℝ) := by linarith
    have key := two_centers T hq s X Y (m*baseShift c*m⁻¹) eq
      (F.fin.shift _) (G.fin.shift _)
      (shift_nonneg T m (fun i => (F.range i).1)) (shift_nonneg T m (fun i => (G.range i).1))
      ((rootNorm_shift T m f).trans_le F.norm) ((rootNorm_shift T m g).trans_le G.norm)
      (by norm_num : (0:ℝ) < 1/8) (by positivity : (0:ℝ) < (u:ℝ)^4)
      (u := 4*e)
      (fun i => (carried T m _ f).trans_le
        ((F.drift _ (opSet_mono w (cap.trans (cost hb)) (hr i))).trans dt))
      (fun i => (carried T m _ g).trans_le
        ((G.drift _ (opSet_mono w (cap.trans (cost hb)) (hr i))).trans dt))
      (fun i => by rw [avg]; exact (carried T m _ B).trans_le (di _ (hr i)))
      (fun i => by rw [avg]; exact (carried T m _ B).trans_le (tr _ i.property))
    rw [avg] at key
    have small : e ≤ ((u:ℝ)^8)⁻¹ :=
      inv_anti₀ (pow_pos pos _) (pow_le_pow_left₀ pos.le (Nat.cast_le.mpr ub) _)
    refine (mass_mono T.wt_nn ?_).trans (key.trans (TwoCenter.clip_cost du small))
    rintro i ⟨hi,lt⟩
    refine ⟨(cov i hi).1,(cov i hi).2,lt.trans_eq ?_⟩
    field_simp
    ring
  intro c r hc hr
  rw [carried,split_base]
  apply (shift_product_drift T fin _ _).trans
  have sm : baseShift (c*((r:k)-1)) ∈ shifts w d := by
    refine shifts_mem.mpr ⟨_,?_,rfl⟩
    rw [map_mul,map_sub,map_one]
    exact opSet_mono _ lo (opSet_mul (opSet_mono _ (Nat.le_succ _) hc)
      (opSet_sub hr (opSet_one _ _)))
  exact (add_le_add (tr _ sm) (di r (opSet_mono _ (by omega) hr))).trans
    (by linarith only [final])

#print axioms glue
end ConcreteF.Child.Witness
