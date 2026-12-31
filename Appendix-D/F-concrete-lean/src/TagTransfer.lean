import VecClipSelected
import TagActual

/-! Positive transfer at a stage with arbitrary later translation and scalar tests. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Positive
open Signed

section
variable {k S : Type*} [Field k] [Fintype S] (T : Table k)
  {f : S → T.Point → ℝ} {g : T.Point → ℝ}
  {X : S → Finset (Posn k)} {Y : Cut S → Finset (Posn k)}
  {τ L u ε ξ δ η : ℝ} {E : T.Active → Prop}

set_option maxHeartbeats 600000 in
theorem pack_series (V : ℕ → S → Finset (Posn k)) (Z P : ℕ → Finset (Posn k)) (U : ℕ → Finset (Posn k))
    {N : ℕ} (he : 0 < ε) (he1 : ε ≤ 1) (hn : 4 ≤ (N:ℝ)*ε^2)
    (hx : 0 ≤ ξ) (small : ξ ≤ ε^2/4)
    (a : Family T f X ξ) (inc : ∀ j < N, ∀ i, V j i ⊆ X i) (sub : ∀ j, ∀ C i, C i = true → Y C ⊆ V j i)
    (count : P = fun j => Common.productSet (Z (j+1)) (familyLen S))
    (one : ∀ j ≤ N, 1 ∈ Z j)
    (comm : ∀ j ≤ N, ∀ x ∈ Z j, ∀ y ∈ Z j, Commute x y)
    (inside : ∀ j < N, P j ⊆ Z j)
    (tr : ∀ j < N, ∀ p ∈ P j, ∀ x ∈ U j, x*p ∈ Z j)
    (nm : ∀ j < N, ∀ p ∈ P j, ∀ i, ∀ y ∈ normalizers (V j) Y i, y*p*y⁻¹ ∈ Z j) :
    ∃ j < N, ∃ q : ↥(P j) → ℝ, IsLaw q ∧
      Mixed T f q (fun _ => U j) (normalizers (V j) Y) ε := by
  subst P
  obtain ⟨j,hj,q,hq,x,y⟩ :=
    Common.common T (weights S) weights_nn (pack T f)
      (pack_finite T a) ((pack_size T a).trans (by norm_num))
      Z (fun j _ => U j) (fun j => normalizers (V j) Y) he he1 hn one comm inside
      (fun j hj p hp _ => tr j hj p hp) nm (fun j hj => pack_drift T (Family.relax T a hx le_rfl (inc j hj)) (sub j) hx small)
  exact ⟨j,hj,q,hq,x,y⟩

end
variable {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {S : Places} {t : ℝ} {d x : ℕ} {L : Layers} {N : ℕ} {T : Table Ground}
  {g : T.Point → ℝ} {f : ↥S → T.Point → ℝ} {ε ξ : ℝ}


variable {h : ℕ → ℕ}
theorem choose_transfer (scale : Signed.Scales act D) (le : d ≤ L.depth)
    (length : jump h N ≤ L.steps) (price : ∀ j < N, primeP ≤ h j ∧ h j ≤ d)
    (card : L.components = familyLen ↥S)
    (he : 0 < ε) (he1 : ε ≤ 1) (hn : 4 ≤ (N:ℝ)*ε^2)
    (hx : 0 ≤ ξ) (small : ξ ≤ ε^2/4)
    (inp : Family T f (fun v : ↥S => extMul D {v.val} t d) ξ) :
    ∃ j < N, ∃ q : ↥(subProd L act h j) → ℝ, IsLaw q ∧
      Mixed T f q (fun _ => L.tests act (jump h j))
        (normalizers (newSingle D L S t d h j) (groups D L.ambient S t d)) ε := by
  have count : subProd L act h =
      fun j => Common.productSet (L.support act (jump h (j+1))) (familyLen ↥S) := by
    funext j
    rw [subProd,Layers.subProducts,card]
  have cut (j : ℕ) (C : Cut ↥S) (i : ↥S) (hi : C i = true) :
      groups D L.ambient S t d C ⊆ newSingle D L S t d h j i :=
    (group_sub_single C i hi).trans Finset.subset_union_left
  exact pack_series T (newSingle D L S t d h) (fun j => L.support act (jump h j))
    (subProd L act h) (fun j => L.tests act (jump h j))
    he he1 hn hx small inp (fun j hj _ => Finset.union_subset dTest_sub (extMul_mono (price j hj).2))
    cut count (fun j _ => L.one_mem scale _) (fun j _ => L.commute scale _)
    (fun j hj => (jump_below L act h j).trans (L.inside scale _ (jump_outer length hj)))
    (fun j hj a ha => L.tr scale _ (jump_outer length hj) a (jump_below L act h j ha))
    (fun _ hj => dynamic_stable scale le length price hj)

#print axioms choose_transfer
end ConcreteF.TriEnergy.Positive
