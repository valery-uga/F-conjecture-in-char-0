import ChildBase

/-! # From the base dilations to every bounded affine list -/
open scoped Classical
open RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Child.Witness

variable {T : Table Ground} {m : Posn Ground} {u b d : ℕ}

theorem affine_drift {f : T.Point → ℝ} (hf : FiniteVec T f) (hb : 1 ≤ b)
    (near : ∀ (c : Ground) (r : Groundˣ), RatFunc.C c ∈ opSet omegaK b →
      RatFunc.C (r:Ground) ∈ opSet omegaK b →
        rootNorm T (shift T (m * base c r * m⁻¹) f - f) ≤ (b:ℝ)⁻¹)
    (s : Ground) (r : Groundˣ) (hs : RatFunc.C s ∈ opSet omegaK b)
    (hr : RatFunc.C (r:Ground) ∈ opSet omegaK b) :
    rootNorm T (shift T (m * (baseShift s * base 0 r) * m⁻¹) f - f) ≤ 3*(b:ℝ)⁻¹ := by
  let two : Groundˣ := Units.mk0 2 (by norm_num)
  have h2 : RatFunc.C (two:Ground) ∈ opSet omegaK b := by
    change RatFunc.C (2:Ground) ∈ _
    rw [map_ofNat,show (2:RatFunc Ground) = 1+1 by ring]
    exact opSet_mono _ hb (opSet_add (opSet_one _ 0) (opSet_one _ 0))
  have h0 : RatFunc.C (0:Ground) ∈ opSet omegaK b := by rw [map_zero]; exact opSet_zero _ _
  have eq : base s two = baseShift s * base 0 two := by
    rw [split_base,show s*((two:Ground)-1) = s by dsimp [two]; ring]
  have form : m * (baseShift s * base 0 r) * m⁻¹ =
      (m * base s two * m⁻¹) * (m * base 0 two * m⁻¹)⁻¹ * (m * base 0 r * m⁻¹) := by
    rw [eq]
    group
  rw [form]
  refine (shift_product_drift T hf _ _).trans ((add_le_add
    ((shift_product_drift T hf _ _).trans (add_le_add (near s two hs h2)
      ((rootNorm_inv_sub T _ f).trans_le (near 0 two h0 h2)))) (near 0 r h0 hr)).trans_eq ?_)
  ring

theorem obtain_affine (hu : 2048 ≤ u) (hb : u ≤ b) (hm : small omegaK b m)
    (hd : E (P b) ≤ d) (test : T.tests omegaK d)
    (size : (T.expand omegaK d).card ≤ 2*T.core.card) (p : Paint) :
    ∃ f : T.Point → ℝ, FiniteVec T f ∧ (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ rootNorm T f ≤ 1 ∧
      mass T.wt (fun i => event T m (E (P b)) p i ∧ f (row T T.core i) < 1/(16*(u:ℝ)^4)) ≤ (u:ℝ)⁻¹/2 ∧
      ∀ (s : Ground) (r : Groundˣ), RatFunc.C s ∈ opSet omegaK b → RatFunc.C (r:Ground) ∈ opSet omegaK b →
        rootNorm T (shift T (m * (baseShift s * base 0 r) * m⁻¹) f - f) ≤ 3*(b:ℝ)⁻¹ := by
  obtain ⟨f,hf,range,norm,h,near⟩ := obtain_base hu hb hm hd test size p
  exact ⟨f,hf,range,norm,h,affine_drift hf (by omega) near⟩

#print axioms obtain_affine
end ConcreteF.Child.Witness
