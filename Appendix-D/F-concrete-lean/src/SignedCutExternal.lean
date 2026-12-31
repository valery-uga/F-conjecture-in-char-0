import SignedCutDynamic

/-!
# Individual-place witnesses with no norm restriction elsewhere

For a singleton v the final dilation and translation lists constrain
only the v-coordinate. Growth at all other places is absorbed by the
jump to the next stage. The current denominator depends solely on
earlier requested depths.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed

variable {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {S : Places} {t : ℝ} {d x : ℕ} {L : Layers} {N : ℕ} {T : Table Ground}
  {b g : T.Point → ℝ} {c : ↥S → T.Point → ℝ} {ε ξ τ u δ η η₀ r : ℝ}
  {F : T.Active → Prop} {h : ℕ → ℕ}

/-- Combined translation and dilation requests on just one place. -/
def targets (act : Ground → Posn Ground) (D : Groundˣ → Posn Ground)
    (S : Places) (t : ℝ) (d n : ℕ) (v : ↥S) :=
  placeShifts act {v.val} d n ∪ extMul D {v.val} t d

theorem dynamic_requests (scale : Scales act D) (ad : Adequate L S x t ε)
    {j : ℕ} (outer : jump h j < L.steps) (price : h j ≤ x) :
    Requests (targets act D S t (h j) (4*(2*L.denom (jump h j))))
      (cutTests act L S (splitDepth x) (jump h j))
      (fun _ => L.tests act (jump h j))
      (normalizers (newSingle D L S t (selectionDepth x) h j)
        (groups D L.ambient S t (selectionDepth x))) := by
  have old := ad.req scale outer
  refine ⟨?_,old.2⟩
  intro v
  let M := newSingle D L S t (selectionDepth x) h j v
  let n := 4*(2*L.denom (jump h j))
  have pos : 0 < n := by have := L.denom_pos (jump h j); unfold n; positivity
  have depth : h j ≤ splitDepth x := price.trans ((E.grows _).trans (E.grows _))
  have c : Contracts (singleTests act D L S t (splitDepth x) (selectionDepth x) (jump h j) v)
      M (L.tests act (jump h j)) :=
    (old.1 v).mono Finset.subset_union_left (Finset.Subset.refl _)
  intro p hp
  rcases Finset.mem_union.mp hp with tr|di
  · exact c p (Finset.mem_union_left _ (add_mono _ _ depth pos le_rfl tr))
  exact Or.inl (Finset.mem_union_right _ di)

theorem enlarged_norm (motion : PairMotion T c r (allGroups D S t d))
    (hr : 0 ≤ r) (small : 8*r ≤ ξ) :
    Normalized T c ξ (fun v : ↥S => extMul D {v.val} t d) (allGroups D S t d) := by
  have e : (fun v : ↥S => extMul D {v.val} t d) =
      fun j => allGroups D S t d (alone j) := by
    funext j
    rw [allGroups,restrict_alone]
  rw [e]
  exact normal_of_pair T motion hr small

set_option maxHeartbeats 680000 in
theorem select_dynamic (ad : Adequate L S x t ε) (scale : Scales act D)
    (length : jump h N ≤ L.steps) (price : ∀ j < N, primeP ≤ h j ∧ h j ≤ x)
    (rt : Rates τ (clipSize τ δ) u ε ξ δ η)
    (he : 0 < ε) (he1 : ε ≤ 1) (hn : 4 ≤ (N:ℝ)*ε^2) (sm : ξ ≤ ε^2/4)
    (inp : Input T b g c ξ)
    (norm : Normalized T c ξ (fun v : ↥S => extMul D {v.val} t (selectionDepth x))
      (allGroups D S t (selectionDepth x)))
    (dg : Moves T g (L.support act 0) (2*ε))
    (sep : ∀ j < L.steps, ∀ C, DisjointTest T F (cutTests act L S (splitDepth x) j C)
      (cutTests act L S (splitDepth x) j (complementCut C)) (level τ δ) (δ/10^6) u) :
    ∃ j < N, ∃ q : ↥(subProd L act h j) → ℝ, IsLaw q ∧
      Result T F b g (fun i => |avgShift T q Subtype.val (c i)|)
        (targets act D S t (h j) (4*(2*L.denom (jump h j)))) τ (level τ δ) δ η := by
  have le : selectionDepth x ≤ L.depth := (Nat.le_succ _).trans ad.price
  have step (z : ℕ) : z ≤ splitDepth z := (E.grows _).trans (E.grows _)
  have pr (j : ℕ) (hj : j < N) : primeP ≤ h j ∧ h j ≤ selectionDepth x :=
    ⟨(price j hj).1,(price j hj).2.trans ((step x).trans (step _))⟩
  obtain ⟨j,hj,q,hq,avg⟩ :=
    choose_dynamic scale le length pr ad.count he he1 hn rt.hx sm inp norm
  have out := jump_outer length hj
  have inc := jump_below L act h j
  have m : Moves T g (subProd L act h j) (2*ε) :=
    fun p hp => dg _ (L.support_start (L.inside scale _ out (inc hp)))
  exact ⟨j,hj,q,hq,from_average T rt inp hq m (inc.trans (L.products_tests scale _))
    (dynamic_requests scale ad out (price j hj).2) avg (sep _ out)⟩

set_option maxHeartbeats 750000 in
theorem external
    (ad : Adequate L S x t (workError τ δ η₀ η)) (scale : Scales act D)
    (length : jump h (stages (workError τ δ η₀ η)) ≤ L.steps)
    (price : ∀ j < stages (workError τ δ η₀ η), primeP ≤ h j ∧ h j ≤ x)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η₀) (hη : 0 < η)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK x)
    (hn : Tree.levels (cutError τ δ η₀/2) ≤ x)
    (ex : TranslationExclusion T F (Z.image act)
      ((δ/10^6/4)*(separationLevel (level τ δ) (δ/10^6))^2) η₀)
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (L.support act 0) (2*workError τ δ η₀ η))
    (hr : 0 ≤ r) (pr : r ≤ (workPrecision τ δ η₀ η)^2/4096)
    (side : PairOutput T b c r)
    (motion : PairMotion T c r (allGroups D S t (selectionDepth x))) :
    ∃ j < stages (workError τ δ η₀ η), ∃ q : ↥(subProd L act h j) → ℝ, IsLaw q ∧
      Result T F b g (fun i => |avgShift T q Subtype.val (c i)|)
        (targets act D S t (h j) (4*(2*L.denom (jump h j)))) τ (level τ δ) δ η := by
  have hu : 0 < cutError τ δ η₀ :=
    separationError_pos (level_bounds ht ht1 hd hd1).1 (by positivity) he
  obtain ⟨rt,pos,one,_,sm,_⟩ := cut_rates ht ht1 hd hd1 hu hη
  obtain ⟨inp,dr⟩ := input_bridge side fg ng bg ht ht1 hd hd1 he hη pr
  exact select_dynamic ad scale length price rt pos one (stages_bound pos) sm inp
    (enlarged_norm motion hr dr) dg fun _ hj =>
    ad.separates scale hz ht ht1 hd hd1 he hn ex hj

#print axioms dynamic_requests
#print axioms external
end ConcreteF.TriEnergy.Signed
