import LoneDilateWindow

/-!
# A two-ray star producing an almost invariant witness

At multiplicity two the center is the only point of its color on the
two tested rays. The witness is one eighth of the uniform average of
the translated lone-point test. Its values on the original core and
all its prescribed dilation errors are proved simultaneously.
-/
open scoped Classical
open ExplicitCurve (E)
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.TwoCenter

theorem lone_witness {k : Type*} [Field k] (T : Table k)
    {w : k} {u d : ℕ} {x y z b l : RatFunc k}
    (hu : 100 ≤ u) (hd : E u ≤ d) (h : T.tests w d)
    (size : (T.expand w d).card ≤ 2*T.core.card)
    (p : Paint) (hl : l ≠ 0)
    (px : x ∈ sectionPlane b l) (py : y ∈ sectionPlane b l) (pz : z ∈ sectionPlane b l)
    (hx : x ∈ opSet w u) (hy : y ∈ opSet w u) (hz : z ∈ opSet w u) :
    ∃ f : T.Point → ℝ, FiniteVec T f ∧ (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ rootNorm T f ≤ 1 ∧
      (∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w u →
        rootNorm T (shift T (dilation x r) f - f) ≤ (u:ℝ)⁻¹) ∧
      ∀ i : T.Active, p.val (T.colors i x) = 1 → p.val (T.colors i y) = 2 →
        p.val (T.colors i z) = 3 →
        (∀ r ∈ opSet w (E u), r ∈ onRays x {y-x,z-x} → p.val (T.colors i r) = 1 → r = x) →
        1/8 ≤ f (i.1.val,i.2) := by
  obtain ⟨F,live,hF,err⟩ := Star.choose w hu hx
  let W := Star.window T (T.expand w d) x (Star.sample F y z) p
  let v := (1/8:ℝ) • W
  have finite : FiniteVec T v := (Star.window_finite T _ _ _ _).smul _
  have mass : sqNorm T W ≤ 2 :=
    Star.window_bound T hu hd h size p hl px py pz hx hy hz hF
  have norm : rootNorm T v ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨zero_le_one,?_⟩
    change sqNorm T ((1/8:ℝ) • W) ≤ _
    rw [sqNorm_smul]
    linarith only [mass]
  have range (i : T.Point) : 0 ≤ v i ∧ v i ≤ 1 := by
    have q : 0 ≤ W i := flag_nn _
    have t : W i ≤ 1 := flag_le _
    change 0 ≤ 1/8 * W i ∧ 1/8 * W i ≤ 1
    constructor <;> linarith only [q,t]
  refine ⟨Star.average T F v,Star.average_finite T F finite,Star.average_range T live range,
    Star.average_norm T live finite norm,?_,?_⟩
  · intro r hr
    exact Star.average_drift T live finite norm (by omega) _ (err r hr)
  intro i cx cy cz alone
  apply le_of_eq
  symm
  apply Star.average_value T live
  intro g hg
  change 1/8 * W (T.act g⁻¹ (i.1.val,i.2)) = 1/8
  have e : W (T.act g⁻¹ (i.1.val,i.2)) = 1 :=
    Star.window_hits T hu hd p hy hz hF i cx cy cz alone hg
  rw [e,mul_one]

#print axioms lone_witness
end ConcreteF.TwoCenter
