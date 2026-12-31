import ArchVector

/-! At the external width the contraction test can use a reciprocal integer. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}
variable {a e z h s₀ : ℚ}

open Invariant
open ConcreteF.TriEnergy.Residual.FixedField (frameSize frame_big)
open JointWindow (UnitVector Across)
variable {f : ↥(sites s) → T.Point → ℝ} {g : R} {l : Fin 2}

theorem initial_pay (hx : Outer x) :
    E (frameSize (seed x)) ≤ jump 10000 x ∧
    Initial.tolerance x ≤ Invariant.drift (frameSize (seed x)) := by
  have hi : primeP ≤ seed x := hx.large.trans ((jump 40).grows _)
  have a : Residual.FixedField.starInput (seed x) ≤ jump 41 x :=
    (Residual.FixedField.star_paid hi).trans (Price.budget le_rfl)
  have b : E (frameSize (seed x)) ≤ jump 45 x :=
    Price.budget (Price.budget (Price.budget (Price.budget a)))
  have paid := b.trans (jump_order (by decide : 45 ≤ 10000) _)
  have he := frame_big hi
  have d := payment he
  exact ⟨paid,(WordEst.inv_mono (p100 (he.trans (E.grows _))) paid).trans
    ((drift_low he).1.trans (pow_le_of_le_one d.1.pos.le d.2.1 (by decide : (2:ℕ) ≠ 0)))⟩

theorem scale_test (core : Core T) (hx : Outer x) (o : Initial.Offer T x) (live : Initial.Live o)
    (l : Fin 2) (ν : InfinitePlace Ground) :
    ∃ N : ℕ, 0 < N ∧ N ≤ E (E (o.w l)) ∧ ∃ r : Groundˣ, r.val = (N:Ground)⁻¹ ∧
      oneScalar T (exposed o l ν) 1 r (seed x) (loss (seed x)/10^6) := by
  have low := (E.grows _).trans (o.earlier l)
  have hi : primeP ≤ seed x := hx.large.trans ((jump 40).grows _)
  have big := o.big.trans low
  have early : x+2 ≤ seed x := (Nat.add_le_add le_rfl (by decide : 2 ≤ 9)).trans
    ((SecondChart.plus_nine (p100 hx.large)).trans (P_le_jump 40 _))
  obtain ⟨pc,dr⟩ := initial_pay hx
  have ac := pc.trans (live.1.trans low)
  have fs := (E.grows _).trans ac
  have cap := ((jump 620000).grows _).trans ((o.cost l).trans (Initial.long hx))
  have dep : H 2 ExplicitCurve.identity (E (o.w l)) ≤ jump 620000 (o.w l) := by
    rw [←jump_eq]; exact ((jump 2).mono (E_le_jump 0 _)).trans (jump_comp (by decide) (by decide))
  obtain ⟨hg,dg⟩ := offered o l ν
  obtain ⟨r,eq,test⟩ := contract_arch ν core hi le_rfl (top hi) (h:=(1:R)) one_ne_zero
    ⟨0,1,by simp [RationalSections.LabelHeight.lin]⟩ (opSet_one _ _) ac
    (WordEst.inv_mono (p100 big) (E.grows _)) (fs.trans cap) early hg
    (dg.weaken (Finset.Subset.refl _) le_rfl dep dr)
  let N := samplerDenom (o.w l) (seed x) (steps (frameSize (seed x)))
  have size : N ≤ E (E (o.w l)) := precision_price (frame_big hi) fs ((drift_low (frame_big hi)).2.trans ac)
  have nn : 0 < N := by
    by_contra! bad
    have h : r.val = (N:Ground)⁻¹ := eq
    rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,inv_zero] at h
    exact r.ne_zero h
  refine ⟨N,nn,size,r,eq,?_⟩
  intro D sc f hf df
  refine (mass_mono T.wt_nn ?_).trans (test D sc f hf df)
  exact fun i h => ⟨⟨h.1.1.2,(exposed_lower hx).trans h.1.2⟩,h.2⟩

#print axioms scale_test
end ConcreteF.Windows.Arch

