import ObliqueMixed
import ChildBaseAverage

/-!
# Mixed dilation drift on the normalized child base

The distance between the two input centers is absorbed into the
translation parameter. A single witness works for every target center
whose displacement can be brought into the additive window.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.Motions ConcreteF.JointWindow
open RationalSections.LabelHeight (sub_comp)
noncomputable section
namespace ConcreteF.ObliqueMixed
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {U : Ground → Posn Ground} {D D' : Groundˣ → Posn Ground}

theorem conjugate_pair (p : Pair U D D') (m : Posn Ground) :
    Pair (fun s => m * U s * m⁻¹) (fun r => m * D r * m⁻¹)
      (fun r => m * D' r * m⁻¹) := by
  let φ := MulAut.conj m
  change Pair (fun s => φ (U s)) (fun r => φ (D r)) (fun r => φ (D' r))
  refine ⟨?_,?_,?_,?_⟩
  · rw [p.zero,map_one]
  · intro s t
    rw [p.add,map_mul]
  · intro r s
    rw [← map_inv,← map_mul,← map_mul,p.conj]
  intro r s h
  rw [← map_inv,← map_mul,p.ratio r s h]

theorem base_ratio (c : Ground) (r : Groundˣ) (s : Ground) (hr : r.val = (s+1)⁻¹) :
    (Child.base c r)⁻¹ * Child.base 0 r = baseShift (c*s) := by
  rw [← Child.base_inv]
  ext1 R
  simp only [Equiv.Perm.mul_apply,Child.base_apply,baseShift_apply,sub_comp,inv_inv,
    inv_mul_cancel,Units.val_inv_eq_inv_val,mul_zero,add_zero]
  have e : r.val⁻¹ = s+1 := by rw [hr,inv_inv]
  rw [← mul_assoc,mul_sub,mul_one,inv_mul_cancel₀ r.ne_zero,e,add_sub_cancel_right,
    mul_comm s c]

theorem base_pair (m : Posn Ground) (c : Ground) :
    Pair (fun s => m * baseShift (c*s) * m⁻¹)
      (fun r => m * Child.base c r * m⁻¹) (fun r => m * Child.base 0 r * m⁻¹) := by
  apply conjugate_pair (U:=fun s => baseShift (c*s)) (D:=Child.base c) (D':=Child.base 0)
  refine ⟨?_,?_,?_,base_ratio c⟩
  · ext1 R
    simp
  · intro s t
    rw [mul_add,baseShift_add]
  intro r s
  rw [Child.Witness.conj,mul_left_comm]

theorem base_split (m : Posn Ground) {c : Ground} (hc : c ≠ 0) (e : Ground) (r : Groundˣ) :
    m * Child.base e r * m⁻¹ =
      (m * baseShift (c*(e*(r.val-1)/c)) * m⁻¹) * (m * Child.base 0 r * m⁻¹) := by
  rw [mul_div_cancel₀ _ hc,Child.Witness.split_base e]
  group

variable {T : Table Ground} {S : Places} {β τ η v : ℝ} {d : ℕ}
    {f g b : T.Point → ℝ} {m : Posn Ground} {c e : Ground} {r z : Groundˣ}

theorem Strong.base (h : Strong T (fun s => m * baseShift (c*s) * m⁻¹)
    (fun r => m * Child.base 0 r * m⁻¹) S v β τ η d f g b)
    (hc : c ≠ 0)
    (mr : RatFunc.C r.val ∈ opSet omegaK d) (wr : window S 2 r.val)
    (mz : RatFunc.C z.val ∈ opSet omegaK d) (wz : window S 2 z.val)
    (hit : z.val*(e*(r.val-1)/c) ∈ addWin S (shrink β τ η v) d) :
    rootNorm T (shift T (m * Child.base e r * m⁻¹) b-b) ≤ 4*η := by
  rw [base_split m hc e r]
  exact h.mixed (base_pair m c) mr wr mz wz hit

theorem combine_base (hc : c ≠ 0) (hp : Valid β τ η) (hs : S.Nonempty)
    (h0 : 0 < v) (h1 : v ≤ 1) (hf : UnitVector T f) (hg : UnitVector T g)
    (df : Near T f (fun r => m * Child.base c r * m⁻¹) S v (budget β τ η d) (input β τ η))
    (dg : ∀ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK (budget β τ η d) →
      rootNorm T (shift T (m * Child.base 0 r * m⁻¹) g-g) ≤ input β τ η) :
    ∃ b : T.Point → ℝ, Strong T (fun s => m * baseShift (c*s) * m⁻¹)
        (fun r => m * Child.base 0 r * m⁻¹) S v β τ η d f g b ∧
      ∀ (e : Ground) (r z : Groundˣ),
        RatFunc.C r.val ∈ opSet omegaK d → window S 2 r.val →
        RatFunc.C z.val ∈ opSet omegaK d → window S 2 z.val →
        z.val*(e*(r.val-1)/c) ∈ addWin S (shrink β τ η v) d →
        rootNorm T (shift T (m * Child.base e r * m⁻¹) b-b) ≤ 4*η := by
  obtain ⟨b,h⟩ := ObliqueMixed.combine (base_pair m c) hp hs h0 h1 hf hg df dg
  exact ⟨b,h,fun _ _ _ => h.base hc⟩

#print axioms base_pair
#print axioms Strong.base
#print axioms combine_base
end ConcreteF.ObliqueMixed
