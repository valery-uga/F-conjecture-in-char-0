import RayPatternDepth

/-!
# Applying the reciprocal pattern to a row of the actual table

The input set E can be selected after the row has been specified. All
the bounds and the exclusions of B may instead be imposed on a larger
finite set of pairs in advance.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw ConcreteF.RayMatrix
open RationalSections.Compactness
noncomputable section
namespace ConcreteF.RayPattern

variable {k J : Type*} [Field k] {w h c : k} {d : ℕ}
    {E pairs : Finset (k×k)} {Z : Law k} {ε η : ℝ}
    {I Xi : Finset k} {S : Finset (RatFunc k)}

/-- Input data before a successful set of opposite pairs is selected. -/
structure Prepared (w : k) (d : ℕ) (h c : k) (Z : Law k) (ε : ℝ)
    (pairs : Finset (k×k)) (I Xi : Finset k) : Prop where
  hn : h ≠ 0
  hsmall : Cheap w d h
  csmall : Cheap w d c
  ismall : ∀ i ∈ I, Cheap w d i
  xsmall : ∀ x ∈ Xi, x ≠ 0 ∧ Cheap w d x
  psmall : ∀ e ∈ pairs, Cheap w d e.1 ∧ Cheap w d e.2
  zsmall : ∀ z ∈ Z.support, Cheap w d z
  atom : ∀ i, Z.p i ≤ ε
  aff : ∀ i ∈ I, i ≠ 0 → ∀ r ∈ Xi, ∀ r' ∈ Xi, r ≠ r' →
    Change Z ε (phi i r r')

/-- Only readings on the two original rays or on another named ray
are used in the no-B hypothesis. -/
structure Clear (χ : RatFunc k → Fin 4) (h c : k) (Z : Law k)
    (pairs : Finset (k×k)) (I Xi : Finset k) : Prop where
  center : χ 0 = 1
  pair : ∀ e ∈ pairs, χ (point h c e.1) ≠ 1 ∧ χ (point h c e.2) ≠ 1
  other : ∀ i ∈ I, i ≠ 0 → ∀ r ∈ Xi, ∀ r' ∈ Xi, r ≠ r' →
    ∀ z ∈ Z.support, phi i r r' z ≠ 0 → χ (point h (c-1/i) (phi i r r' z)) ≠ 1

theorem phi_ne {i r r' z : k} (hi : i ≠ 0) (hr : r ≠ 0) (hr' : r' ≠ 0)
    (different : r ≠ r') (hz : z ≠ r'/(r'-r)) : phi i r r' z ≠ 0 := by
  apply div_ne_zero _ (mul_ne_zero hr hr')
  apply mul_ne_zero hi
  intro e
  apply hz
  rw [eq_div_iff (sub_ne_zero.mpr different.symm),mul_comm]
  exact (sub_eq_zero.mp e).symm

theorem f_binary (χ : RatFunc k → Fin 4) (h c : k) : Binary (f χ h c) := by
  intro x
  by_cases hx : χ (point h c x) = 2
  · exact .inr (flag_true hx)
  · exact .inl (flag_false hx)

theorem f_zero {χ : RatFunc k → Fin 4} (hc : χ 0 = 1) : f χ h c 0 = 0 := by
  apply flag_false
  simp [point,hc]

theorem OneRay.of_allowed {χ : RatFunc k → Fin 4} {T : ℕ → Law k} {H : Law k} {L : ℕ}
    (valid : ∀ e ∈ E, Allowed T H L e)
    (opposite : ∀ e ∈ E, f χ h c e.1 ≠ f χ h c e.2)
    (cover : uncovered Z (f χ h c) E < η) : OneRay χ h c Z η E := by
  refine ⟨?_,opposite,cover⟩
  intro e he
  obtain ⟨⟨j,_,hx⟩,hy,hz⟩ := valid e he
  exact ⟨(T (j+1)).nz _ hx,hz,(sub_ne_zero.mp (H.nz _ hy)).symm⟩

theorem Prepared.apply [Fintype J] {wt : J → ℝ} {χ : J → RatFunc k → Fin 4}
    (P : Prepared w d h c Z ε pairs I Xi)
    (law : ArrayLaw S wt χ) (nn : ∀ j, 0 ≤ wt j)
    (big : opSet w (d+14) ⊆ S) (p : Paint) {j : J} (pos : 0 < wt j)
    (clear : Clear (p.val ∘ χ j) h c Z pairs I Xi) (sub : E ⊆ pairs) :
    TestsAt S (p.val ∘ χ j) w (d+9) h c Z ε E I Xi := by
  have law' := painted law p
  refine ⟨big,law'.excludes_ops nn big j pos,law'.lines nn j pos,
    P.hn,clear.center,fun e he => clear.pair e (sub he),?_,P.atom,P.aff,?_⟩
  · intro i hi ne r hr r' hr' diff z hz ze
    rw [target_to_point _ _ ne]
    exact clear.other i hi ne r hr r' hr' diff z hz
      (phi_ne ne (P.xsmall _ hr).1 (P.xsmall _ hr').1 diff ze)
  · intro i hi r hr r' hr' e he s hs z hz
    obtain ⟨ex,ey⟩ := P.psmall e (sub he)
    exact ready_ops P.hsmall P.csmall (P.ismall i hi) (P.xsmall _ hr).2 (P.xsmall _ hr').2
       ex ey (P.xsmall _ hs).2 (P.zsmall z hz)

#print axioms Prepared.apply
#print axioms OneRay.of_allowed
end ConcreteF.RayPattern
