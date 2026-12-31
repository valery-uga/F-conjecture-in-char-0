import TagCommon

/-! Select one outer index for the two signed decompositions. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed

section
variable {k I : Type*} [Field k] [Fintype I] (T : Table k)
    {g : T.Point → ℝ} {b : Fin 2 → T.Point → ℝ} {c : Fin 2 → I → T.Point → ℝ}

theorem paired_dynamic (Z P : ℕ → Finset (Posn k))
    (X : ℕ → Finset (Posn k)) (Y : Fin 2 → ℕ → I → Finset (Posn k)) (W : Fin 2 → Cut I → Finset (Posn k))
    {N : ℕ} {ε ξ : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hn : 8 ≤ (N:ℝ)*ε^2)
    (hx : 0 ≤ ξ) (small : ξ ≤ ε^2/4)
    (inp : ∀ l, Input T (b l) g (c l) ξ) (norm : ∀ l, ∀ j < N, Normalized T (c l) ξ (Y l j) (W l))
    (count : P = fun j => Common.productSet (Z (j+1)) (familyLen I))
    (one : ∀ j ≤ N, 1 ∈ Z j)
    (comm : ∀ j ≤ N, ∀ a ∈ Z j, ∀ b ∈ Z j, Commute a b)
    (inside : ∀ j < N, P j ⊆ Z j)
    (tr : ∀ j < N, ∀ a ∈ P j, ∀ x ∈ X j, x*a ∈ Z j)
    (nm : ∀ l, ∀ j < N, ∀ a ∈ P j, ∀ i, ∀ y ∈ normalizers (Y l j) (W l) i, y*a*y⁻¹ ∈ Z j) :
    ∃ j < N, ∀ l, ∃ q : ↥(P j) → ℝ, IsLaw q ∧
      AverageData T (b l) (c l) q (fun _ => X j) (normalizers (Y l j) (W l)) ε := by
  subst P
  obtain ⟨j,hj,sol⟩ :=
    Common.common_pair T (weights I) weights_nn (fun l => vectors T (b l) (c l))
      (fun l => input_finite T (inp l)) (fun l => (input_size T (inp l)).trans (by norm_num))
      Z (fun _ j _ => X j) (fun l j => normalizers (Y l j) (W l)) he he1 hn one comm inside
      (fun _ j hj a ha _ => tr j hj a ha) nm (fun l j hj => packed_drift T (b l) (norm l j hj) hx small)
  refine ⟨j,hj,?_⟩
  intro l
  obtain ⟨q,hq,x,y⟩ := sol l
  exact ⟨q,hq,x,y⟩
end

variable {act : Ground → Posn Ground} {D : Fin 2 → Groundˣ → Posn Ground}
  {S : Places} {t : ℝ} {d x : ℕ} {L : Layers} {N : ℕ} {T : Table Ground}
  {b : Fin 2 → T.Point → ℝ} {g : T.Point → ℝ} {c : Fin 2 → ↥S → T.Point → ℝ}
  {ε ξ τ u δ η η₀ r : ℝ} {F : T.Active → Prop} {h : ℕ → ℕ}

theorem choose_pair (scale : ∀ l, Scales act (D l)) (le : d ≤ L.depth)
    (length : jump h N ≤ L.steps) (price : ∀ j < N, primeP ≤ h j ∧ h j ≤ d)
    (card : L.components = familyLen ↥S)
    (he : 0 < ε) (he1 : ε ≤ 1) (hn : 8 ≤ (N:ℝ)*ε^2)
    (hx : 0 ≤ ξ) (small : ξ ≤ ε^2/4)
    (inp : ∀ l, Input T (b l) g (c l) ξ)
    (norm : ∀ l, Normalized T (c l) ξ (fun v : ↥S => extMul (D l) {v.val} t d) (allGroups (D l) S t d)) :
    ∃ j < N, ∀ l, ∃ q : ↥(subProd L act h j) → ℝ, IsLaw q ∧
      AverageData T (b l) (c l) q (fun _ => L.tests act (jump h j))
        (normalizers (newSingle (D l) L S t d h j) (groups (D l) L.ambient S t d)) ε := by
  have count : subProd L act h =
      fun j => Common.productSet (L.support act (jump h (j+1))) (familyLen ↥S) := by
    funext j
    rw [subProd,Layers.subProducts,card]
  have normal (l : Fin 2) (j : ℕ) (hj : j < N) :
      Normalized T (c l) ξ (newSingle (D l) L S t d h j) (groups (D l) L.ambient S t d) :=
    normal_reduce T (norm l) (fun _ => Finset.union_subset dTest_sub
      (extMul_mono (price j hj).2)) (fun _ => dTest_sub)
  exact paired_dynamic T (fun j => L.support act (jump h j)) (subProd L act h)
    (fun j => L.tests act (jump h j)) (fun l => newSingle (D l) L S t d h) (fun l => groups (D l) L.ambient S t d)
    he he1 hn hx small inp normal count
    (fun j _ => L.one_mem (scale 0) _) (fun j _ => L.commute (scale 0) _)
    (fun j hj => (jump_below L act h j).trans (L.inside (scale 0) _ (jump_outer length hj)))
    (fun j hj a ha => L.tr (scale 0) _ (jump_outer length hj) a (jump_below L act h j ha))
    (fun l _ hj => dynamic_stable (scale l) le length price hj)

#print axioms choose_pair
end ConcreteF.TriEnergy.Signed
