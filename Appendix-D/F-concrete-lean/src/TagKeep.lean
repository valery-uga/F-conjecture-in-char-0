import TagCarry

/-! A retained commuting action can be used to exclude conflicting places
even if the action just added has no exclusion of its own. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy.Positive
open Signed
variable {k S A : Type*} [Field k] [Fintype S] [Fintype A] {T : Table k}
    {f : S → T.Point → ℝ} {g : T.Point → ℝ}
    {X Y : S → Finset (Posn k)} {P Q : Cut S → Finset (Posn k)}
    {q : A → ℝ} {s : A → Posn k}
    {τ L u ε ξ δ η : ℝ} {E : T.Active → Prop}

theorem Family.average (a : Family T f X ξ) (hq : IsLaw q)
    (comm : ∀ i, ∀ y ∈ X i, ∀ j, Commute y (s j)) :
    Family T (fun i => avgShift T q s (f i)) X ξ := by
  obtain ⟨r,hr,dr⟩ := a.motion
  refine ⟨fun i => finiteVec_avgShift T _ _ (a.finite i),fun i => avgShift_nn T hq s (a.pos i),
    ?_,r,hr,fun i y hy => (avgShift_commute_drift T hq s (a.finite i) (comm i y hy)).trans
      (dr i y hy)⟩
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans a.size
  rw [← rootNorm_sq, ← rootNorm_sq]
  exact pow_le_pow_left₀ (rootNorm_nn _ _) (rootNorm_mix_shift_le T hq s (a.finite i)) 2

theorem RadialTests.replace (a : RadialTests T f g q s Y P ε) (hq : IsLaw q)
    (keep : Family T f X ξ) (nn : 0 ≤ ξ) (ok : ξ ≤ 15*ε)
    (sub : ∀ C i, C i = true → Q C ⊆ X i)
    (comm : ∀ C, ∀ y ∈ Q C, ∀ j, Commute y (s j)) :
    RadialTests T f g q s Y Q ε := by
  refine ⟨a.dg,a.db,a.single,fun _ => ξ,?_,?_⟩
  · rw [Fintype.expect_const]
    exact pow_le_pow_left₀ nn ok _
  intro C y hy
  exact (avgShift_commute_drift T hq s (radial_finite T keep.finite C)
    (comm C y hy)).trans (family_moves T nn keep sub C _ hy)

theorem carry_keep (rates : Rates τ L u ε ξ δ η) (hq : IsLaw q)
    (hg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (a : RadialTests T f g q s Y P ε)
    (keep : Family T f X ξ) (ok : ξ ≤ 15*ε)
    (sub : ∀ C i, C i = true → Q C ⊆ X i)
    (comm : ∀ i, ∀ y ∈ X i, ∀ j, Commute y (s j))
    (cuts : ∀ C, ∀ y ∈ Q C, ∀ j, Commute y (s j))
    (sep : ∀ C, DisjointTest T E (Q C) (Q (complementCut C))
      (τ/(2*L)/32) (δ/10^6) u) :
    let y := fun i => avgShift T q s (f i)
    Result T E (radial T f (fullCut S)) g y Y τ (τ/(2*L)/32) δ η ∧ Family T y X ξ :=
  ⟨carry T rates keep.finite keep.pos keep.size hg ng bg hq
    (a.replace hq keep rates.hx ok sub cuts) sep,keep.average hq comm⟩

#print axioms carry_keep
end ConcreteF.TriEnergy.Positive
