import LinearBound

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
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {p x : ℕ} {h : RatFunc Ground}

def Return (χ : RatFunc Ground → Fin 4) (y h : RatFunc Ground) (D : ℕ) :=
  ∃ s : Ground, s ≠ 0 ∧ C s ∈ opSet omegaK D ∧ χ (y+C s*h) = χ y

theorem costs (big : primeP ≤ x) :
    reps (loss x) (loss (jump 110 x)) ≤ jump 112 x ∧
      loss (jump 112 x) ≤ rate (loss x) (loss (jump 110 x)) ∧
      rate (loss x) (loss (jump 110 x)) ≤ 1 := by
  have h := big.trans ((jump 110).grows _)
  have hi := Regular.p100 h
  have a := Regular.Rate.small h (WordEst.inv_mono (Regular.p100 big) ((jump 110).grows _))
  have b := Regular.Rate.small h (le_refl ((jump 110 x:ℝ)⁻¹))
  have e := Child.reps_cost h a b
  have d := (a.multiply b).by_num 4 (by norm_num : (4:ℝ) = ((4:ℕ):ℝ)) (by decide) (by omega)
  have c : E (jump 110 x) ≤ jump 112 x :=
    (E_le_jump 0 _).trans (jump_comp (by decide) (by decide))
  refine ⟨(e.pay (by omega)).trans c,(WordEst.inv_mono (hi.trans (E.grows _)) c).trans
    (d.lower (by omega)),?_⟩
  exact div_le_one_of_le₀ ((mul_le_one₀ (top big) (pos h).le (top h)).trans
    (by norm_num)) (by norm_num)

theorem returns (core : Core T) (large : primeP ≤ p) (le : p ≤ x)
    (lin : isSection h) (small : h ∈ opSet omegaK x)
    (room : jump 124 x ≤ actionDepth) (y : RatFunc Ground) :
    mass T.wt (fun i => Cert (plane p) (T.colors i) ∧ ¬Return (T.colors i) y h (jump 124 x)) ≤
      5*loss x := by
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
  let B := fun (c : Fin 4) (i : T.Active) =>
    T.colors i y = c ∧ ¬Return (T.colors i) y h (jump 124 x)
  have bound (c) : mass T.wt (fun i => B c i ∧ τ ≤ atCore T f i) ≤ loss x := by
    have t := pos (big.trans ((jump 110).grows _))
    have hN := Child.reps_pos (pos big) t
    have ok := ChildSide.no_return hN (B c) (Row.motion h ∘ s) unit t
      (Child.returns_bound (pos big) (top big) t) (fun i => move _ (mem i))
    have ban : Transverse.Avoid T (B c) y h c (E r+1+1) := by
      intro i h
      refine ⟨h.1,fun a ne cost eq => h.2 ⟨a,ne,?_,eq.trans h.1.symm⟩⟩
      have l := sr.trans (paid.trans price)
      exact opSet_mono _ ((Nat.add_le_add l (by decide : 1 ≤ 9)).trans
        (RayStage.prep (Regular.p100 big) (by decide))) cost
    exact (mass_mono T.wt_nn (fun i e => ⟨Transverse.disjoint ban s inj
      (fun i => (Signed.mem_addWin.mp (mem i)).1) i e.1,e.2⟩)).trans ok
  let A := fun c i => B c i ∧ τ ≤ atCore T f i
  have all : mass T.wt (fun i => ∃ c, A c i) ≤ 4*loss x := by
    refine (mass_exists_le _ T.wt_nn A).trans ((Finset.sum_le_sum (fun c _ => bound c)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn miss all).trans_eq (by ring))
  rintro i ⟨cert,no⟩
  rcases lt_or_ge (atCore T f i) τ with low|up
  · exact .inl ⟨cert,low⟩
  exact .inr ⟨_,⟨rfl,no⟩,up⟩

#print axioms returns
end ConcreteF.LinearChild
