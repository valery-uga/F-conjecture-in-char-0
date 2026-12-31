import TagDynamic

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed

variable {act : Ground → Posn Ground} {D : Fin 2 → Groundˣ → Posn Ground}
  {S : Places} {t : ℝ} {d x : ℕ} {L : Layers} {N : ℕ} {T : Table Ground}
  {b : Fin 2 → T.Point → ℝ} {g : T.Point → ℝ} {c : Fin 2 → ↥S → T.Point → ℝ}
  {ε ξ τ u δ η η₀ r : ℝ} {F : T.Active → Prop} {h : ℕ → ℕ}

set_option maxHeartbeats 680000 in
theorem select_pair (ad : Adequate L S x t ε) (scale : ∀ l, Scales act (D l))
    (length : jump h N ≤ L.steps) (price : ∀ j < N, primeP ≤ h j ∧ h j ≤ x)
    (rt : Rates τ (clipSize τ δ) u ε ξ δ η)
    (he : 0 < ε) (he1 : ε ≤ 1) (hn : 8 ≤ (N:ℝ)*ε^2) (sm : ξ ≤ ε^2/4)
    (inp : ∀ l, Input T (b l) g (c l) ξ)
    (norm : ∀ l, Normalized T (c l) ξ (fun v : ↥S => extMul (D l) {v.val} t (selectionDepth x))
      (allGroups (D l) S t (selectionDepth x)))
    (dg : Moves T g (L.support act 0) (2*ε))
    (sep : ∀ j < L.steps, ∀ C, DisjointTest T F (cutTests act L S (splitDepth x) j C)
      (cutTests act L S (splitDepth x) j (complementCut C)) (level τ δ) (δ/10^6) u) :
    ∃ j < N, ∀ l, ∃ q : ↥(subProd L act h j) → ℝ, IsLaw q ∧
      Result T F (b l) g (fun i => |avgShift T q Subtype.val (c l i)|)
        (targets act (D l) S t (h j) (4*(2*L.denom (jump h j)))) τ (level τ δ) δ η := by
  have le : selectionDepth x ≤ L.depth := (Nat.le_succ _).trans ad.price
  have step (z : ℕ) : z ≤ splitDepth z := (E.grows _).trans (E.grows _)
  have pr (j : ℕ) (hj : j < N) : primeP ≤ h j ∧ h j ≤ selectionDepth x :=
    ⟨(price j hj).1,(price j hj).2.trans ((step x).trans (step _))⟩
  obtain ⟨j,hj,result⟩ :=
    choose_pair scale le length pr ad.count he he1 hn rt.hx sm inp norm
  have out := jump_outer length hj
  have inc := jump_below L act h j
  have m : Moves T g (subProd L act h j) (2*ε) :=
    fun p hp => dg _ (L.support_start (L.inside (scale 0) _ out (inc hp)))
  refine ⟨j,hj,?_⟩
  intro l
  obtain ⟨q,hq,avg⟩ := result l
  exact ⟨q,hq,from_average T rt (inp l) hq m (inc.trans (L.products_tests (scale l) _))
    (dynamic_requests (scale l) ad out (price j hj).2) avg (sep _ out)⟩

set_option maxHeartbeats 750000 in
theorem paired_external
    (ad : Adequate L S x t (workError τ δ η₀ η)) (scale : ∀ l, Scales act (D l))
    (length : jump h (2*stages (workError τ δ η₀ η)) ≤ L.steps)
    (price : ∀ j < 2*stages (workError τ δ η₀ η), primeP ≤ h j ∧ h j ≤ x)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η₀) (hη : 0 < η)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK x)
    (hn : Tree.levels (cutError τ δ η₀/2) ≤ x)
    (ex : TranslationExclusion T F (Z.image act)
      ((δ/10^6/4)*(separationLevel (level τ δ) (δ/10^6))^2) η₀)
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (L.support act 0) (2*workError τ δ η₀ η))
    (hr : 0 ≤ r) (pr : r ≤ (workPrecision τ δ η₀ η)^2/4096)
    (side : ∀ l, PairOutput T (b l) (c l) r)
    (motion : ∀ l, PairMotion T (c l) r (allGroups (D l) S t (selectionDepth x))) :
    ∃ j < 2*stages (workError τ δ η₀ η), ∀ l, ∃ q : ↥(subProd L act h j) → ℝ, IsLaw q ∧
      Result T F (b l) g (fun i => |avgShift T q Subtype.val (c l i)|)
        (targets act (D l) S t (h j) (4*(2*L.denom (jump h j)))) τ (level τ δ) δ η := by
  have hu : 0 < cutError τ δ η₀ :=
    separationError_pos (level_bounds ht ht1 hd hd1).1 (by positivity) he
  obtain ⟨rt,pos,one,_,sm,_⟩ := cut_rates ht ht1 hd hd1 hu hη
  have bridge (l) := input_bridge (side l) fg ng bg ht ht1 hd hd1 he hη pr
  have cost : 8 ≤ ((2*stages (workError τ δ η₀ η):ℕ):ℝ)*(workError τ δ η₀ η)^2 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    unfold workError; linarith only [stages_bound pos]
  exact select_pair ad scale length price rt pos one cost sm (fun l => (bridge l).1)
    (fun l => enlarged_norm (motion l) hr (bridge l).2) dg fun _ hj =>
    ad.separates (scale 0) hz ht ht1 hd hd1 he hn ex hj

#print axioms paired_external
end ConcreteF.TriEnergy.Signed
