import VecClipDisjoint
import VecBasicJoint

/-!
# Generating the averaging lists for separation

For this application only, one can avoid the arbitrary-normalizer part
of the general common averaging argument. Choose the first factors of
the decompositions sufficiently near the identity. Repeated pairwise
products then stay in the prescribed window. The list is fixed before
the weight vector or the minimizing average is known.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k] {X Y C : Finset (Posn k)} {u : ℝ}

/-- All products of length at most 2^n, with the identity as padding. -/
def splitPool (X : Finset (Posn k)) : ℕ → Finset (Posn k)
  | 0 => insert 1 X
  | n+1 => (splitPool X n).image₂ (· * ·) (splitPool X n)

theorem splitPool_one (X : Finset (Posn k)) (n : ℕ) : 1 ∈ splitPool X n := by
  induction n with
  | zero => exact Finset.mem_insert_self _ _
  | succ n ih => exact Finset.mem_image₂.mpr ⟨1,ih,1,ih,one_mul _⟩

theorem splitPool_mono (X : Finset (Posn k)) : Monotone (splitPool X) := by
  apply monotone_nat_of_le_succ
  intro n a ha
  exact Finset.mem_image₂.mpr ⟨1,splitPool_one _ _,a,ha,one_mul _⟩

theorem splitPool_sub (X : Finset (Posn k)) (n : ℕ) : X ⊆ splitPool X n :=
  (Finset.subset_insert _ _).trans (splitPool_mono X (Nat.zero_le _))

theorem splitPool_commute {y : Posn k} (comm : ∀ x ∈ X, Commute y x)
    (n : ℕ) : ∀ a ∈ splitPool X n, Commute y a := by
  induction n with
  | zero =>
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|h
    · exact Commute.one_right _
    exact comm _ h
  | succ n ih =>
    intro a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_image₂.mp ha
    exact (ih b hb).mul_right (ih c hc)

theorem splitPool_cost {w : k} {d : ℕ} (sm : ∀ x ∈ X, small w d x)
    (n : ℕ) :
    ∀ a ∈ splitPool X n, ∃ m, small w m a ∧ m + 4 ≤ (d+4)*2^n := by
  induction n with
  | zero =>
    intro a ha
    refine ⟨d,?_,by simp⟩
    rcases Finset.mem_insert.mp ha with rfl|h
    · exact small.one _ _
    exact sm _ h
  | succ n ih =>
    intro a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_image₂.mp ha
    obtain ⟨m,hm,em⟩ := ih _ hb
    obtain ⟨l,hl,el⟩ := ih _ hc
    exact ⟨_,hm.mul hl,by rw [pow_succ,← mul_assoc]; omega⟩

theorem splitPool_small {w : k} {d : ℕ} (sm : ∀ x ∈ X, small w d x)
    (n : ℕ) (a : Posn k) (ha : a ∈ splitPool X n) : small w ((d+4)*2^n) a := by
  obtain ⟨m,h,b⟩ := splitPool_cost sm n a ha
  exact h.mono (by omega)

variable (T : Table k)

/-- The first test list may be chosen as the indicated finite product set.
No cardinality of the place sets is needed in the height of this recursion. -/
theorem splitAverage_of_products (hu : 0 < u)
    (fac : ∀ c ∈ C, ∃ x ∈ X, ∃ y ∈ Y, c = x*y ∧ ∀ r ∈ X, Commute y r) :
    SplitAverage T C (splitPool X (Tree.levels (u/2))) Y u := by
  intro g hg _ bg
  let N := Tree.levels (u/2)
  have pos : 0 < N := Nat.succ_pos _
  have a : familySq T (fun _ : Unit => 1) (fun _ => g) ≤ (N:ℝ)*(u/2)^2 := by
    have q : sqNorm T g ≤ 1 := (rootNorm_sq T g).symm.le.trans (pow_le_one₀ (rootNorm_nn T g) bg)
    simpa [familySq,wgt] using q.trans (Tree.levels_spec (by positivity : 0 < u/2)).le
  have witnesses := joint_stopping T (fun _ : Unit => 1) (fun _ => zero_le_one)
    (fun _ => g) (fun _ => hg) (splitPool X) (splitPool X) id pos
    (fun n _ => ⟨1,splitPool_one X n⟩)
    (fun n _ => splitPool_mono X (Nat.le_succ _))
    (fun _ _ x hx y hy => ⟨x*y,Finset.mem_image₂.mpr ⟨x,hx,y,hy,rfl⟩,rfl⟩)
    (by positivity : 0 < u/2) a
  obtain ⟨n,hn,q,hq,drift⟩ := witnesses
  let b := avgShift T q Subtype.val g
  have near (p : Posn k) (hp : p ∈ splitPool X n) : rootNorm T (shift T p b-b) ≤ u := by
    simpa [familyNorm,familySq,wgt,rootNorm,b,show 2*(u/2)=u by ring] using drift p hp
  refine ⟨splitPool X n,q,splitPool_mono X hn.le,hq,near,?_⟩
  intro c hc
  obtain ⟨x,hx,y,hy,eq,comm⟩ := fac c hc
  exact ⟨x,y,eq,hy,splitPool_commute comm n,near x (splitPool_sub X n hx)⟩

theorem separationError_pos {τ δ η : ℝ} (ht : 0 < τ) (hd : 0 < δ) (he : 0 < η) :
    0 < separationError τ δ η := by
  unfold separationError separationL
  positivity

theorem disjoint_products {E : T.Active → Prop} {τ δ η : ℝ}
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η)
    (ex : TranslationExclusion T E C ((δ/4)*(separationLevel τ δ)^2) η)
    (fac : ∀ c ∈ C, ∃ x ∈ X, ∃ y ∈ Y, c = x*y ∧ ∀ r ∈ X, Commute y r) :
    DisjointTest T E (splitPool X (Tree.levels (separationError τ δ η/2)))
      Y τ δ (separationError τ δ η) :=
  disjoint_windows T ht ht1 hd hd1 he ex
    (splitAverage_of_products T (separationError_pos ht hd he) fac)

#print axioms splitPool_cost
#print axioms splitAverage_of_products
#print axioms disjoint_products
end ConcreteF.TriEnergy
