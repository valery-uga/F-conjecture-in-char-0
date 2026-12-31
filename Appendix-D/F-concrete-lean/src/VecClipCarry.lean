import VecClipPieces

/-!
# Passing a positive place family through a common averaging law

This proves the support transfer of Note I §6 after the individual drift
bounds have been supplied. We use the Euclidean lengths on cuts. The
auxiliary pieces from VecClipPieces sum to the initial vector exactly, so
the signed-sum argument applies with no residual error.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Positive
open Signed (Moves atCore)

variable {k S A : Type*} [Field k] [Fintype S] [Fintype A] (T : Table k)
  {f : S → T.Point → ℝ} {g : T.Point → ℝ}
  {X : S → Finset (Posn k)} {ranges : Cut S → Finset (Posn k)}
  {q : A → ℝ} {s : A → Posn k}
  {τ L u ε ξ δ η : ℝ} {E : T.Active → Prop}

structure RadialTests (f : S → T.Point → ℝ) (g : T.Point → ℝ)
    (q : A → ℝ) (s : A → Posn k) (X : S → Finset (Posn k))
    (ranges : Cut S → Finset (Posn k)) (ε : ℝ) : Prop where
  dg : ∀ a, rootNorm T (shift T (s a) g-g) ≤ 2*ε
  db : ∀ a, rootNorm T (shift T (s a) (avgShift T q s (radial T f (fullCut S))) -
    avgShift T q s (radial T f (fullCut S))) ≤ 2*ε
  single : ∃ r : S → ℝ, (∑ j, (r j)^2) ≤ (20*ε)^2 ∧
    ∀ j, Moves T (avgShift T q s (f j)) (X j) (r j)
  cut : ∃ d : Cut S → ℝ, (𝔼 C, (d C)^2) ≤ (15*ε)^2 ∧
    ∀ C, Moves T (avgShift T q s (radial T f C)) (ranges C) (d C)

theorem conflict_cut (hq : IsLaw q) (hf : ∀ i, FiniteVec T (f i))
    (size : ∑ i, sqNorm T (f i) ≤ 1)
    (sep : ∀ C, DisjointTest T E (ranges C) (ranges (complementCut C))
      (τ/(2*L)/32) (δ/10^6) u)
    {d : Cut S → ℝ}
    (move : ∀ C, Moves T (avgShift T q s (radial T f C)) (ranges C) (d C))
    (C : Cut S) (hC : d C ≤ u) (hO : d (complementCut C) ≤ u) :
    mass T.wt (fun i => E i ∧
      τ/(2*L)/32 ≤ |avgShift T q s (Signed.part T (piece T f) C) (row T T.core i)| ∧
      τ/(2*L)/32 ≤ |avgShift T q s (Signed.part T (piece T f) (complementCut C))
        (row T T.core i)|) ≤ δ/10^6 := by
  let p := fun C => avgShift T q s (radial T f C)
  have fin (A : Cut S) : FiniteVec T (p A) := finiteVec_avgShift T q s (radial_finite T hf A)
  have norm (A : Cut S) : rootNorm T (p A) ≤ 1 :=
    (rootNorm_mix_shift_le T hq s (radial_finite T hf A)).trans (radial_norm T hf size A)
  have nn (A : Cut S) : 0 ≤ p A := avgShift_nn T hq s (radial_nn T _ _)
  have mh (A : Cut S) (low : d A ≤ u) : Moves T (p A) (ranges A) u :=
    fun y hy => (move A y hy).trans low
  refine le_trans ?_ (sep C (p C) (p (complementCut C)) (fin _) (fin _) (nn _)
    (nn _) (norm _) (norm _) (mh _ hC) (mh _ hO))
  apply mass_mono T.wt_nn
  rintro i ⟨hi,a,b⟩
  exact ⟨hi,a.trans (avg_part_le T hq s f C _),
    b.trans (avg_part_le T hq s f (complementCut C) _)⟩

theorem carry (rates : Signed.Rates τ L u ε ξ δ η)
    (hf : ∀ i, FiniteVec T (f i)) (nf : ∀ i, 0 ≤ f i)
    (size : ∑ i, sqNorm T (f i) ≤ 1)
    (hg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1) (hq : IsLaw q)
    (tests : RadialTests T f g q s X ranges ε)
    (sep : ∀ C, DisjointTest T E (ranges C) (ranges (complementCut C))
      (τ/(2*L)/32) (δ/10^6) u) :
    Signed.Result T E (radial T f (fullCut S)) g (fun j => avgShift T q s (f j))
      X τ (τ/(2*L)/32) δ η := by
  refine ⟨fun i => finiteVec_avgShift T q s (hf i),
    fun i => avgShift_nn T hq s (nf i),?_,?_,?_⟩
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) size
    rw [← rootNorm_sq, ← rootNorm_sq]
    exact pow_le_pow_left₀ (rootNorm_nn _ _) (rootNorm_mix_shift_le T hq s (hf i)) 2
  · obtain ⟨r,hr,mv⟩ := tests.single
    exact ⟨r,hr.trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) rates.he) rates.final 2),mv⟩
  · obtain ⟨d,hd,mv⟩ := tests.cut
    have err : rootNorm T (radial T f (fullCut S) - ∑ i, piece T f i) ≤ ξ := by
      rw [piece_sum,sub_self,rootNorm_zero]
      exact rates.hx
    have step := Signed.on_table T hq s E (radial_finite T hf (fullCut S)) hg
      (piece_finite T hf) (radial_nn T _ _) ng (radial_norm T hf size _) bg
      rates.ht rates.hL rates.hu rates.hd rates.hd1 rates.many rates.small rates.he
      rates.eh rates.hx rates.xh tests.dg tests.db err d hd (conflict_cut T hq hf size sep mv)
    refine lt_of_le_of_lt (mass_mono T.wt_nn ?_) step
    rintro i ⟨hE,hf',hg',none⟩
    refine ⟨hE,hf',hg',fun j => ?_⟩
    exact lt_of_not_ge (fun hi => none ⟨j,hi.trans (avg_piece_le T hq s (nf j) _)⟩)

/-- The same loss controls the event of original coverage at any place
when the new family has no covering place. -/
theorem carry_any {y : S → T.Point → ℝ}
    (out : Signed.Result T E (radial T f (fullCut S)) g y X τ L δ η) :
    mass T.wt (fun i => E i ∧ (∃ j, τ ≤ atCore T (f j) i) ∧ τ ≤ atCore T g i ∧
       ¬∃ j, L ≤ atCore T (y j) i) < δ := by
  refine lt_of_le_of_lt (mass_mono T.wt_nn ?_) out.cover
  rintro i ⟨hE,⟨j,hj⟩,hg,miss⟩
  exact ⟨hE,hj.trans (le_radial T (C := fullCut S) (i := j) rfl f _),hg,miss⟩

#print axioms conflict_cut
#print axioms carry
#print axioms carry_any
end ConcreteF.TriEnergy.Positive
