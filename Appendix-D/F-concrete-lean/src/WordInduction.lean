import WordPrices
import WordPartition

/-!
# One quantitative alphabet step in the density Hales–Jewett theorem

The partition and random block substitution are the finite lemmas
of DensityHalesJewett (Jan Hubička et al., Apache 2.0, as in FullProof).
Two finite descents of the extremal density replace the passage to
its infimum. The outer one compares the base dimension to the entire
collection of blocks. The inner one gives uniform sections.
-/
open scoped Classical
open DensityHalesJewett Combinatorics
open ExplicitCurve
noncomputable section
namespace ConcreteF.WordEst
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000

variable {α : Type} [Fintype α] [Nonempty α] {A : Size} {x q i j d n : ℕ}

theorem block_impossible (h : Bound α A)
    (hx : 100 ≤ x) (ha : Fintype.card (Option α) ≤ x)
    (eq : i = A (P x)) (price : q = P (P i)) (hd : q ≤ d)
    (hj : j = bank A 14 d) (hn : n = bank A 20 d)
    (hr : (x:ℝ)⁻¹ ≤ extremal (Option α) (Fin n))
    (quiet : extremal (Option α) (Fin d) ≤ extremal (Option α) (Fin n) + (q:ℝ)⁻¹) :
    False := by
  have ca : Fintype.card α ≤ x :=
    (Nat.le_succ _).trans (Fintype.card_option.symm.le.trans ha)
  have xi : x ≤ i := ((P.grows x).trans (A.grows _)).trans eq.symm.le
  have iq : i ≤ q := ((P.grows i).trans (P.grows _)).trans price.symm.le
  have xq := xi.trans iq
  have xd := xq.trans hd
  have qpos := (show 0 < x by omega).trans_le xq
  have hqpos := inv_pos_of (hx.trans xq)
  have hρ := (inv_pos_of hx).trans_le hr
  have hε := inv_mono (hx.trans xq) hd
  have sep := separation hx xi ca hr
  rw [←price] at sep
  have hp := h (P x) (hx.trans (P.grows _)) (ca.trans (P.grows _))
  rw [←eq] at hp
  have part := simultaneous h (hx.trans xd) (ca.trans xd) (le_refl d) hε (Fin j)
    (hj.symm.le.trans (Fintype.card_fin _).symm.le)
  have pay : sectionCost (Option α) (Fin i ⊕ (Fin i × Fin j)) q ≤ n :=
    (section_room A (hx.trans xd) (ha.trans xd) (iq.trans hd) hj.le hd).trans hn.symm.le
  obtain ⟨m,B,hB,hpoint⟩ := sections qpos pay
  refine random_block_contradiction (α := α) (I := Fin i) (J := Fin j) (η := Fin d)
    (R := Word (Option α) (Fin m)) hρ hqpos (by positivity) sep ?_ ?_ B hB ?_ ?_
  · intro S free
    exact (density_fintype_irrel _ _ S).le.trans ((density_le_extremal free).trans hp)
  · intro D insensitive
    obtain ⟨k,U,p,c⟩ := part D insensitive
    exact ⟨k,U,p,c⟩
  · intro z
    exact (hpoint z).trans (prob_fintype_irrel _ _ _).le
  intro r W
  exact (density_fintype_irrel _ _ _).le.trans
    ((subspace_local_extremal (B r) (hB r) W).trans quiet)

theorem step (h : Bound α A) : Bound (Option α) (bank A 22) := by
  intro x hx ha
  let i := A (P x)
  let q := P (P i)
  have m : x ≤ q := (P.grows x).trans ((A.grows _).trans
    ((P.grows _).trans (P.grows _)))
  have qpos := (show 0 < x by omega).trans_le m
  obtain ⟨d,hd,ends,quiet⟩ := flat_size (bank A 20) qpos
    (fun n => extremal (Option α) (Fin n))
    (fun _ => extremal_nonneg _ _) (fun _ => extremal_le_one _ _)
  have long : bank A 20 d ≤ bank A 22 x := ends.trans (end_level A (first_level A x))
  by_contra! bad
  exact block_impossible h hx ha (i:=i) (q:=q) (j:=bank A 14 d)
    rfl rfl hd rfl rfl (bad.le.trans (ext_le _ long)) quiet

#print axioms block_impossible
#print axioms step
end ConcreteF.WordEst
