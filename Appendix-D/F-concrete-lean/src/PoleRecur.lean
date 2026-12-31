import PoleChoices

/-!
# Finite color returns along every bounded linear direction

The label being tested need not itself be linear. Four applications
of recurrence give a nonzero shift preserving its color on the
regular event except on mass 5/x.
-/
open scoped Classical
open ExplicitCurve (E P)
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Windows ConcreteF.Physical
open ConcreteF.Child (rate reps)
open ConcreteF.JointWindow (UnitVector)
open ConcreteF.TriEnergy.Residual.FixedField (sites width)
open ConcreteF.TriEnergy.Signed (atCore)
open RatFunc (C)
noncomputable section
namespace ConcreteF.Windows.PoleWork
open ConcreteF.LinearChild (loss pos top translation costs)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {p x : ℕ} {h : RatFunc Ground}

def Recur (χ : RatFunc Ground → Fin 4) (D : ℕ) :=
  ∃ u : Groundˣ, C u.val ∈ opSet omegaK D ∧ χ (C u.val) = χ 0 ∧ χ (C (1+u.val)) = χ 1

theorem no_pair {N d D : ℕ} (s : Fin N → Ground)
    (inj : Function.Injective s) (short : ∀ j, C (s j) ∈ opSet omegaK d)
    (le : d+1 ≤ D) (c : Fin 4 × Fin 4) (i : T.Active)
    (hi : T.colors i 0 = c.1 ∧ T.colors i 1 = c.2 ∧ ¬Recur (T.colors i) D) :
    noReturn T (fun j => T.colors j 0 = c.1 ∧ T.colors j 1 = c.2 ∧ ¬Recur (T.colors j) D)
      (Row.motion 1 ∘ s) i := by
  refine ⟨hi,?_⟩
  intro a b ne j hj eq
  have h (z : RatFunc Ground) : T.colors j z = T.colors i (C (s a-s b) + z) := by
    have v := T.read_act (Row.motion 1 (s b) * (Row.motion 1 (s a))⁻¹) (row T T.core i) z
    simp only [Function.comp_apply] at eq
    rw [eq,Transverse.rev] at v
    change T.colors j z = T.colors i (Row.motion 1 (s a-s b) z) at v
    simpa only [Row.motion,Motions.translation_apply,mul_one] using v
  have nz := sub_ne_zero.mpr (inj.ne ne)
  apply hi.2.2
  refine ⟨Units.mk0 _ nz,?_,?_,?_⟩
  · rw [Units.val_mk0,map_sub]; exact opSet_mono _ le (opSet_sub (short _) (short _))
  · simpa using (h 0).symm.trans (hj.1.trans hi.1.symm)
  rw [Units.val_mk0,map_add,map_one,add_comm]
  exact (h 1).symm.trans (hj.2.1.trans hi.2.1.symm)

theorem recurrence (core : Core T) (large : primeP ≤ p) (le : p ≤ x)
    (room : jump 124 x ≤ actionDepth) :
    mass T.wt (fun i => Cert (plane p) (T.colors i) ∧ ¬Recur (T.colors i) (jump 124 x)) ≤
      17*loss x := by
  have lin : isSection (1:RatFunc Ground) := ⟨0,1,by simp [RationalSections.LabelHeight.lin]⟩
  have small := opSet_one omegaK x
  have big := large.trans le
  obtain ⟨few,dep,one⟩ := costs big
  have price : jump (2+120) (jump 112 x) ≤ jump 123 x := jump_comp (by decide) (by decide)
  have old := price.trans (jump_order (by decide : 123 ≤ 124) _)
  obtain ⟨r,lo,paid,f,unit,ac,miss⟩ := translation core 2 large le ((jump 112).grows _)
    (le_refl _) dep one lin small (old.trans room)
  have high := big.trans (((jump 112).grows _).trans lo)
  have sr : E r+1 ≤ jump 2 r :=
    (Nat.add_le_add (E_le_jump 0 _) (by decide : 1 ≤ 9)).trans
      (RayStage.prep (Regular.p100 high) (by decide))
  obtain ⟨s,inj,mem⟩ := Child.samples_add high (Child.samples_cap r)
    (Child.samples_width high) (few.trans (lo.trans (P.grows _)))
  have move := ac.weaken (Finset.Subset.refl _) (Second.width_step high) sr le_rfl
  let τ := loss (jump 110 x)
  let B := fun (c : Fin 4 × Fin 4) (i : T.Active) =>
    T.colors i 0 = c.1 ∧ T.colors i 1 = c.2 ∧ ¬Recur (T.colors i) (jump 124 x)
  have bound (c) : mass T.wt (fun i => B c i ∧ τ ≤ atCore T f i) ≤ loss x := by
    have t := pos (big.trans ((jump 110).grows _))
    have hN := Child.reps_pos (pos big) t
    have ok := ChildSide.no_return hN (B c) (Row.motion 1 ∘ s) unit t
      (Child.returns_bound (pos big) (top big) t) (fun i => move _ (mem i))
    have l := sr.trans (paid.trans price)
    have hi := (Nat.add_le_add l (by decide : 1 ≤ 9)).trans
      (RayStage.prep (Regular.p100 big) (by decide : 123 < 124))
    exact (mass_mono T.wt_nn (fun i e => ⟨no_pair s inj
      (fun i => (Signed.mem_addWin.mp (mem i)).1) hi c i e.1,e.2⟩)).trans ok
  let A := fun c i => B c i ∧ τ ≤ atCore T f i
  have all : mass T.wt (fun i => ∃ c, A c i) ≤ 16*loss x := by
    refine (mass_exists_le _ T.wt_nn A).trans ((Finset.sum_le_sum (fun c _ => bound c)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; norm_num [Fintype.card_prod]
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn miss all).trans_eq (by ring))
  rintro i ⟨cert,no⟩
  rcases lt_or_ge (atCore T f i) τ with low|up
  · exact .inl ⟨cert,low⟩
  exact .inr ⟨(_, _),⟨rfl,rfl,no⟩,up⟩

#print axioms recurrence
end ConcreteF.Windows.PoleWork
