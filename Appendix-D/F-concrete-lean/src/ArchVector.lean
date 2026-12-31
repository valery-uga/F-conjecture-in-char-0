import ArchContract

/-! Control of an individual vector from a family with a square-sum bound. -/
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

theorem family_norm {U : ↥(sites s) → Finset (Posn Ground)}
    (a : Family T f U η) (i : ↥(sites s)) : rootNorm T (f i) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [rootNorm_sq,one_pow]
  exact (Finset.single_le_sum (f:=fun j => sqNorm T (f j))
    (fun _ _ => sqNorm_nn _ _) (Finset.mem_univ i)).trans a.size

theorem placed_arch (a : placed T g s n w η f) (nn : 0 ≤ η) (ν : InfinitePlace Ground) :
    Across T (f (idx s ν)) (Row.motion g) {Sum.inl ν} (loss w) n η := by
  obtain ⟨r,hr,mv⟩ := a.motion
  have fee : r (idx s ν) ≤ η := le_of_sq_le_sq
    ((Finset.single_le_sum (f:=fun i => r i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ (idx s ν))).trans hr) nn
  intro z hz
  obtain ⟨mem,win⟩ := Signed.mem_addWin.mp hz
  exact (mv (idx s ν) _ ((placeShifts_mem _ _).mpr ⟨z,mem,win,rfl⟩)).trans fee

theorem offered (o : Initial.Offer T x) (l : Fin 2) (ν : InfinitePlace Ground) :
    UnitVector T (o.y l (idx o.s ν)) ∧
    Across T (o.y l (idx o.s ν)) (Row.motion 1) {Sum.inl ν} (loss (o.w l))
      (jump 620000 (o.w l)) (Initial.tolerance x) := by
  have a := o.family l
  have nn : 0 ≤ Initial.tolerance x := inv_nonneg.mpr (Nat.cast_nonneg _)
  refine ⟨⟨a.finite _,a.pos _,o.value _ _,family_norm a _⟩,placed_arch ?_ nn _⟩
  unfold placed
  rw [show Row.motion (1:R) = Signed.moveConst by funext z; simp [Row.motion,Signed.moveConst]]
  exact Family.relax T a nn le_rfl (fun _ => Finset.subset_union_left)

theorem exposed_lower (hx : Outer x) : loss (seed x) ≤ Regular.level x Initial.loss := by
  have h := hx.large
  have est : P (E x) ≤ seed x := (P_le_jump 0 _).trans
    (((jump 0).mono (E_le_jump 0 _)).trans (jump_comp (by decide) (by decide)))
  exact (WordEst.inv_mono (p100 (h.trans ((E.grows _).trans (P.grows _)))) est).trans
    (Initial.level hx).2.2

#print axioms offered
end ConcreteF.Windows.Arch

