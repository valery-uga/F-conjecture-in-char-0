import RayCount

/-!
# Weight-preserving embeddings and the third-direction bound

Use the embeddings gᵤᵥ on events rather than assume equality of the masses
of two independently specified tests. The second half specializes the
input counts to translates of V and of −V as in Note D, (7).
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.RayCount
variable {I J V : Type*} [Fintype I] [Fintype J]

def pushed (W : J → Prop) (g : J ↪ I) (i : I) : Prop :=
  ∃ j, W j ∧ g j = i

theorem push_integral {w : I → ℝ} {μ : J → ℝ}
    (W : J → Prop) (g : J ↪ I) (hw : ∀ j, w (g j) = μ j) (P : I → Prop) :
    mass w (fun i => pushed W g i ∧ P i) =
      mass μ (fun j => W j ∧ P (g j)) := by
  let f := fun i => w i * flag (pushed W g i ∧ P i)
  let A := Finset.univ.image g
  have sub : A ⊆ Finset.univ := Finset.subset_univ _
  have vanish : ∀ i ∈ Finset.univ, i ∉ A → f i = 0 := by
    intro i _ no
    have bad : ¬ pushed W g i := by
      rintro ⟨j,_,rfl⟩
      exact no (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simp [f,bad]
  change (∑ i, f i) = _
  rw [← Finset.sum_subset sub vanish, show A = Finset.univ.image g by rfl,
    Finset.sum_image g.injective.injOn]
  refine Finset.sum_congr rfl fun j _ => ?_
  have iff : pushed W g (g j) ↔ W j := by
    constructor
    · rintro ⟨a,wa,e⟩
      exact g.injective e ▸ wa
    · exact fun h => ⟨_,h,rfl⟩
  simp [f,hw,iff]

theorem push_mass {w : I → ℝ} {μ : J → ℝ}
    (W : J → Prop) (g : J ↪ I) (hw : ∀ j, w (g j) = μ j) :
    mass w (pushed W g) = mass μ W := by
  simpa only [and_true] using push_integral W g hw (fun _ => True)

variable [Fintype V]

/-- Application with embeddings in both orientations. For the first
rich color the order of the fixed and varying directions is reversed. -/
theorem push_bound {w : I → ℝ} {μ : J → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) (W : J → Prop) (g : V → V → J ↪ I)
    (hw : ∀ u v, u ≠ v → ∀ j, w (g u v j) = μ j)
    (R : I → V → Prop) {δ κ : ℝ}
    (eligible : V → V → V → J → Prop)
    (exception : ∀ u v l, u ≠ v →
      mass μ (fun j => W j ∧ R (g u v j) l ∧ ¬ eligible u v l j) ≤ δ)
    (count : ∀ u l j, W j →
      ((Finset.univ.filter fun v => u ≠ v ∧ eligible u v l j).card : ℝ)
           ≤ κ * Fintype.card V) :
    ThirdBound w (fun u v => pushed W (g u v)) R μ W δ κ := by
  exact from_transport hμ (fun u v l j => R (g u v j) l) eligible
    (fun u v l ne => push_integral W _ (hw u v ne) (fun i => R i l)) exception count

variable [Nonempty V]

theorem push_contradiction {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {μ : J → ℝ} (hμ : ∀ j, 0 ≤ μ j) (W : J → Prop)
    (C D : I → V → Prop) (g : V → V → J ↪ I)
    (wt : ∀ u v, u ≠ v → ∀ j, w (g u v j) = μ j)
    {q δ κ : ℝ} {M : ℕ} (hN : 2 ≤ Fintype.card V)
    (hq : 0 ≤ q) (d : 0 ≤ δ) (k : 0 ≤ κ)
    (mp : 0 < M) (mb : 128 ≤ (M:ℝ)*q)
    (gap : 2*δ+4*κ < q/(8*(M:ℝ)))
    (lo : q/2 ≤ mass μ W) (hi : mass μ W ≤ 2)
    (cover : ∀ u v j, u ≠ v → W j → C (g u v j) u ∧ D (g u v j) v)
    (hits : RayHits w C D)
    (okC okD : V → V → V → J → Prop)
    (excC : ∀ u v l, u ≠ v →
      mass μ (fun j => W j ∧ C (g v u j) l ∧ ¬ okC u v l j) ≤ δ)
    (excD : ∀ u v l, u ≠ v →
      mass μ (fun j => W j ∧ D (g u v j) l ∧ ¬ okD u v l j) ≤ δ)
    (cntC : ∀ u l j, W j →
      ((Finset.univ.filter fun v => u ≠ v ∧ okC u v l j).card : ℝ)
           ≤ κ * Fintype.card V)
    (cntD : ∀ u l j, W j →
      ((Finset.univ.filter fun v => u ≠ v ∧ okD u v l j).card : ℝ)
           ≤ κ * Fintype.card V) : False := by
  refine contradiction hw hμ hN hq d k mp mb gap lo hi
    (Wuv := fun u v => pushed W (g u v)) (fun u v n => push_mass W _ (wt u v n)) ?_
    hits (push_bound hμ W (fun u v => g v u) (fun u v n => wt v u n.symm)
      C okC excC cntC) (push_bound hμ W g wt D okD excD cntD)
  rintro u v i ne ⟨j,hj,rfl⟩
  exact cover u v j ne hj

#print axioms push_integral
#print axioms push_contradiction
end ConcreteF.RayCount
