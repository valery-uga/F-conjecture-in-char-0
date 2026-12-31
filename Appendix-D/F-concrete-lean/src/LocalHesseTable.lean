import LocalHessePass
import FRPoleAll

/-!
# From period tests on a finite table to the global pole estimate

Both the matrix and period quotients are used here. They can have
different depths. The mass bound on the weights follows from disjointness
and the single height at the horizontal triangle.
-/
open scoped Classical Matrix BigOperators
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Final.PoleData ConcreteF.Motions
noncomputable section
namespace ConcreteF.Table

variable {K V : Type*} [Field K] [Fintype V]
    (T : Table K) {w : K} {d : ℕ}

/-- Disjoint subweights with a named horizontal triangle have total at
most one, regardless of the number of places or the number of rows. -/
theorem pole_total (h : T.tests w d) (W : V → T.Active → ℝ)
    (nn : ∀ v i, 0 ≤ W v i) (under : ∀ v i, W v i ≤ T.wt i)
    (active : ∀ v i, 0 < W v i → ∃ p, T.poleNaming p i)
    (disj : ∀ i v v', 0 < W v i → 0 < W v' i → v = v') :
    (∑ v, ∑ i, W v i) ≤ 1 := by
  let s : Finset (RatFunc K) := {RatFunc.X,0,1}
  have sub : s ⊆ opSet w d := Finset.insert_subset (opSet_X _ _)
    (Finset.insert_subset (opSet_zero _ _) (Finset.singleton_subset_iff.mpr (opSet_one _ _)))
  have hb : height s ≤ 1 := by
    apply plane_le (o := 0) (one_ne_zero : (1 : RatFunc K) ≠ 0)
    intro u hu
    refine ⟨u,?_,by simp⟩
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨1,0,by simp [lin]⟩
    · exact ⟨0,0,by simp [lin]⟩
    exact ⟨0,1,by simp [lin]⟩
  have b : mass T.wt (fun i => seen s (T.colors i)) ≤ 1 := by
    rw [T.law h s sub]
    unfold H
    exact_mod_cast hb
  refine le_trans ?_ b
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases pos : ∃ v, 0 < W v i
  · obtain ⟨v,hv⟩ := pos
    obtain ⟨p,hp⟩ := active v i hv
    have a : seen s (T.colors i) := by
      apply (paint_iff p s (T.colors i)).mp
      rw [seen_image]
      simp only [poleNaming,constantAt,map_zero,map_one] at hp
      simp only [s,Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,
        Function.comp_apply,hp.2.2,hp.1,hp.2.1]
    rw [flag_true a,mul_one,Finset.sum_eq_single_of_mem v (Finset.mem_univ _) (by
      intro u _ ne
      exact le_antisymm (not_lt.mp (fun hu => ne (disj _ _ _ hu hv))) (nn u i))]
    exact under v i
  exact (Finset.sum_nonpos (fun v _ => not_lt.mp (fun hv => pos ⟨v,hv⟩))).trans
    (mul_nonneg (T.wt_nn i) (flag_nn _))

variable {A O : Type*} [CommRing A] [Fintype A] [CommRing O] [DecidableEq V]
    {R R' Z J : V → Type*}
    [∀ v, CommRing (R v)] [∀ v, Nontrivial (R v)] [∀ v, Fintype (R v)]
    [∀ v, CommRing (R' v)] [∀ v, Nontrivial (R' v)] [∀ v, Fintype (R' v)]
    [∀ v, CommRing (Z v)] [∀ v, Nontrivial (Z v)] [∀ v, Fintype (Z v)]
    [∀ v, Fintype (J v)]
    {G : QuotientLift O K (∀ v, R v)}
    {L : ∀ v, QuotientLift O K (R v)} {L' : ∀ v, QuotientLift O K (R' v)}
    {π : ∀ v, R v →+* Z v} {π' : ∀ v, R' v →+* Z v} {ζ : O}

theorem joint_pole_control
    (same : ∀ v, (L v).emb = G.emb) (red : ∀ v x, (L v).red x = G.red x v)
    (link : ∀ v, (L v).DepthLink (L' v) (π v) (π' v))
    (hz : ∀ v, ((L v).red ζ)^2 + (L v).red ζ + 1 = 0)
    (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816)
    (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (u : A → K) (hu : Function.Injective u) (mem : ∀ a, RatFunc.C (u a) ∈ opSet w d)
    (hsmall : ∀ a b, (e : a ≠ b) → small w d (PoleData.affine (u a) (u b) (hu.ne e)))
    (W : V → T.Active → ℝ) (nn : ∀ v i, 0 ≤ W v i) (under : ∀ v i, W v i ≤ T.wt i)
    (active : ∀ v i, 0 < W v i → ∃ p, T.poleNaming p i)
    (disj : ∀ i v v', 0 < W v i → 0 < W v' i → v = v')
    (ρ : ∀ v, A →+* R' v) (surj : ∀ v, Function.Surjective (ρ v))
    (rare : ∀ v, nonunitRate (R' v) ≤ 1/2)
    (pass : V → T.Active → PoleSample L ζ → Prop)
    (P : ∀ v, PoleData (R' v) K (J v)) (ξ : V → K)
    (tests : ∀ p, T.PoleInputs u p (T.namedPositive W p) ρ
      (poleC G L L' ζ) pass P ξ (2^24)) :
    PoleControl Z W (polePass pass) (globalPoleTest G L ζ π)
      (fun v i => overCap (poleRes G L ζ π v) (pass v i) (2^24)) := by
  have exc := T.all_pole_exceptions h size u hu mem hsmall W under active disj
    ρ surj rare (poleC G L L' ζ) (poleRes G L ζ π) pass
    (poleC_units same red link ζ) (poleC_diff same red link ζ) P ξ
    (by decide : 0 < (2^24:ℕ)) tests
  have total := T.pole_total h W nn under active disj
  unfold overCap at exc ⊢
  simp only [Nat.cast_pow, Nat.cast_ofNat] at exc ⊢
  exact pole_control_of_exceptions same red hz hr π W pass nn total exc

#print axioms pole_total
#print axioms joint_pole_control
end ConcreteF.Table
