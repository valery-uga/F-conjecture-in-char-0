import SignedCutSkip

/-!
# Common average with arbitrary later test depths

After the width has been announced, allow an arbitrary finite depth
for the new requests. The additive tests are dealt with by contraction.
The dilation tests are dealt with by refining the next support.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed

section
variable {k I : Type*} [Field k] [Fintype I] (T : Table k)
    {b g : T.Point → ℝ} {c : I → T.Point → ℝ}

theorem common_dynamic (Z P : ℕ → Finset (Posn k))
    (X : ℕ → Finset (Posn k)) (Y : ℕ → I → Finset (Posn k)) (W : Cut I → Finset (Posn k))
    {N : ℕ} {ε ξ : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hn : 4 ≤ (N:ℝ)*ε^2)
    (hx : 0 ≤ ξ) (small : ξ ≤ ε^2/4)
    (inp : Input T b g c ξ) (norm : ∀ j < N, Normalized T c ξ (Y j) W)
    (count : P = fun j => Common.productSet (Z (j+1)) (familyLen I))
    (one : ∀ j ≤ N, 1 ∈ Z j)
    (comm : ∀ j ≤ N, ∀ a ∈ Z j, ∀ b ∈ Z j, Commute a b)
    (inside : ∀ j < N, P j ⊆ Z j)
    (tr : ∀ j < N, ∀ a ∈ P j, ∀ x ∈ X j, x*a ∈ Z j)
    (nm : ∀ j < N, ∀ a ∈ P j, ∀ i, ∀ y ∈ normalizers (Y j) W i, y*a*y⁻¹ ∈ Z j) :
    ∃ j < N, ∃ q : ↥(P j) → ℝ, IsLaw q ∧
      AverageData T b c q (fun _ => X j) (normalizers (Y j) W) ε := by
  subst P
  obtain ⟨j,hj,q,hq,x,y⟩ :=
    Common.common T (weights I) weights_nn (vectors T b c)
      (input_finite T inp) ((input_size T inp).trans (by norm_num))
      Z (fun j _ => X j) (fun j => normalizers (Y j) W) he he1 hn one comm inside
      (fun j hj a ha _ => tr j hj a ha) nm (fun j hj => packed_drift T b (norm j hj) hx small)
  exact ⟨j,hj,q,hq,x,y⟩

theorem normal_reduce {Y Y' : I → Finset (Posn k)} {U U' : Cut I → Finset (Posn k)} {ξ : ℝ}
    (n : Normalized T c ξ Y U) (y : ∀ i, Y' i ⊆ Y i) (u : ∀ C, U' C ⊆ U C) :
    Normalized T c ξ Y' U' := by
  obtain ⟨r,hr,m⟩ := n.single
  exact ⟨⟨r,hr,fun i p hp => m i p (y i hp)⟩,fun C p hp => n.cut C p (u C hp)⟩

end

variable {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {S : Places} {t : ℝ} {d x : ℕ} {L : Layers} {N : ℕ} {T : Table Ground}
  {b g : T.Point → ℝ} {c : ↥S → T.Point → ℝ} {ε ξ : ℝ}

/-- From dynamically requested depths, produce the next scale without
knowledge of any averaging weights. -/
def jump (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => jump h j + 1 + CRT.scalarBound (h j)

variable {h : ℕ → ℕ}
theorem jump_strict (h : ℕ → ℕ) : StrictMono (jump h) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [jump]
  omega

def newSingle (D : Groundˣ → Posn Ground) (L : Layers) (S : Places) (t : ℝ) (d : ℕ)
    (h : ℕ → ℕ) (j : ℕ) (v : ↥S) :=
  singles D L.ambient S t d v ∪ extMul D {v.val} t (h j)

def subProd (L : Layers) (act : Ground → Posn Ground) (h : ℕ → ℕ) (j : ℕ) :=
  L.subProducts act (jump h (j+1))

theorem jump_outer (length : jump h N ≤ L.steps) {j : ℕ} (hj : j < N) :
    jump h j < L.steps := ((jump_strict h) hj).trans_le length

theorem jump_below (L : Layers) (act : Ground → Posn Ground) (h : ℕ → ℕ) (j : ℕ) :
    subProd L act h j ⊆ L.products act (jump h j) :=
  L.subProducts_sub (jump_strict h (Nat.lt_succ_self j))

theorem dynamic_stable (scale : Scales act D) (le : d ≤ L.depth)
    (length : jump h N ≤ L.steps) (price : ∀ j < N, primeP ≤ h j ∧ h j ≤ d)
    {j : ℕ} (hj : j < N) (a : Posn Ground) (ha : a ∈ subProd L act h j)
    (i : Idx ↥S) (y : Posn Ground)
    (hy : y ∈ normalizers (newSingle D L S t d h j) (groups D L.ambient S t d) i) :
    y*a*y⁻¹ ∈ L.support act (jump h j) := by
  have lo := jump_outer length hj
  have hp := jump_below L act h j ha
  rcases i with z|(v|C)
  · exact normal_stable (S := S) (t := t) scale le lo a hp (.inl z) y hy
  · rcases Finset.mem_union.mp hy with hm|hm
    · exact normal_stable (S := S) (t := t) scale le lo a hp (oneAt v) y hm
    exact L.far_nm scale (jump_strict h (Nat.lt_succ_self j))
      lo (price j hj).1 ((price j hj).2.trans le) (by rw [jump]) a ha
      (B := {v.val}) (t := t) y hm
  · exact normal_stable (S := S) (t := t) scale le lo a hp (subset C) y hy

theorem choose_dynamic (scale : Scales act D) (le : d ≤ L.depth)
    (length : jump h N ≤ L.steps) (price : ∀ j < N, primeP ≤ h j ∧ h j ≤ d)
    (card : L.components = familyLen ↥S)
    (he : 0 < ε) (he1 : ε ≤ 1) (hn : 4 ≤ (N:ℝ)*ε^2)
    (hx : 0 ≤ ξ) (small : ξ ≤ ε^2/4)
    (inp : Input T b g c ξ)
    (norm : Normalized T c ξ (fun v : ↥S => extMul D {v.val} t d) (allGroups D S t d)) :
    ∃ j < N, ∃ q : ↥(subProd L act h j) → ℝ, IsLaw q ∧
      AverageData T b c q (fun _ => L.tests act (jump h j))
        (normalizers (newSingle D L S t d h j) (groups D L.ambient S t d)) ε := by
  have count : subProd L act h =
      fun j => Common.productSet (L.support act (jump h (j+1))) (familyLen ↥S) := by
    funext j
    rw [subProd,Layers.subProducts,card]
  have normal (j : ℕ) (hj : j < N) :
      Normalized T c ξ (newSingle D L S t d h j) (groups D L.ambient S t d) :=
    normal_reduce T norm (fun _ => Finset.union_subset dTest_sub
      (extMul_mono (price j hj).2)) (fun _ => dTest_sub)
  exact common_dynamic T (fun j => L.support act (jump h j)) (subProd L act h)
    (fun j => L.tests act (jump h j)) (newSingle D L S t d h) (groups D L.ambient S t d)
    he he1 hn hx small inp normal count
    (fun j _ => L.one_mem scale _) (fun j _ => L.commute scale _)
    (fun j hj => (jump_below L act h j).trans (L.inside scale _ (jump_outer length hj)))
    (fun j hj a ha => L.tr scale _ (jump_outer length hj) a (jump_below L act h j ha))
    (fun _ hj => dynamic_stable scale le length price hj)

#print axioms choose_dynamic
end ConcreteF.TriEnergy.Signed
