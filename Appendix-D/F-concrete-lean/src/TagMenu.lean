import TagPlaneBranch

/-! Charging the failed certificate and the local loss over the finite triangle menu. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (Menu loss pos top count_at)
open ExplicitCurve (H E P Size count)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {h : RatFunc Ground} {p x b j : ℕ} {τ δ η τ' δ' : ℝ}
    {B A : T.Active → Prop}

theorem Delayed.enlarge (a : Delayed T A h j b τ δ η)
    (ex : mass T.wt (fun i => B i ∧ ¬A i) ≤ δ') :
    Delayed T B h j b τ (δ+δ') η := by
  intro K d bd room
  obtain ⟨r,dr,c,f,hf,bad⟩ := a K d bd room
  refine ⟨r,dr,c,f,hf,(mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn bad ex)⟩
  rintro i ⟨on,no⟩
  by_cases hi : A i
  · exact .inl ⟨hi,no⟩
  exact .inr ⟨on,hi⟩

theorem Delayed.relax (a : Delayed T B h j b τ δ η)
    (lo : τ' ≤ τ) (hi : δ ≤ δ') : Delayed T B h j b τ' δ' η := by
  intro K d bd room
  obtain ⟨r,dr,c,f,hf,bad⟩ := a K d bd room
  exact ⟨r,dr,c,f,hf,(mass_mono T.wt_nn (fun _ i =>
    ⟨i.1,fun ⟨v,hv⟩ => i.2 ⟨v,lo.trans hv⟩⟩)).trans (bad.trans hi)⟩

theorem void_supply (no : ∀ i, ¬B i) (nn : 0 ≤ δ) :
    Delayed T B h j b τ δ η := by
  intro K d bd room
  refine ⟨d,le_rfl,ExplicitCurve.pays_call (H j) K d,fun _ => (0:T.Point → ℝ),
    ⟨fun _ => finiteVec_zero T,fun _ => le_rfl,?_,fun _ => 0,?_,?_⟩,?_⟩
  · simp [sqNorm_zero]
  · simpa using sq_nonneg η
  · intro i a _
    rw [shift_zero,sub_self,rootNorm_zero]
  simpa [mass,emptyAt,no,flag] using nn

theorem menu_error (big : primeP ≤ p) (le : p ≤ x) :
    (Fintype.card (Menu p):ℝ)*(75*loss (jump 3 x)) ≤ loss x := by
  let u := jump 1 x
  have xu := (jump 1).grows x
  have a : 100 ≤ u := (p100 big).trans (le.trans xu)
  have h : 75 ≤ u := by omega
  have cost : Fintype.card (Menu p)*75*x ≤ jump 3 x := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (count_at big le) h) xu).trans ?_
    rw [←sq,←pow_succ]
    exact (Row.Sc.pow_le_P a (by decide)).trans
      ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))
  have good := primeP_prime.pos.trans_le (big.trans le)
  have hp : (0:ℝ) < x := Nat.cast_pos.mpr good
  have hq : (0:ℝ) < jump 3 x := Nat.cast_pos.mpr (good.trans_le ((jump 3).grows x))
  rw [loss,loss,←mul_assoc,←div_eq_mul_inv,←one_div,div_le_div_iff₀ hq hp,one_mul]
  exact_mod_cast cost

theorem menu_level {v : ℕ} (big : primeP ≤ p) (le : p ≤ x) (early : jump 1 x ≤ v) :
    loss (P v) ≤ loss v / (Fintype.card (Menu p):ℝ) := by
  let _ := LinearChild.populated p
  have hi := big.trans (le.trans (((jump 1).grows _).trans early))
  have nz : (0:ℝ) < Fintype.card (Menu p) := Nat.cast_pos.mpr Fintype.card_pos
  have vp : (0:ℝ) < v := Nat.cast_pos.mpr (primeP_prime.pos.trans_le hi)
  have price : v * Fintype.card (Menu p) ≤ P v :=
    (Nat.mul_le_mul_left v ((count_at big le).trans early)).trans
      ((sq v).symm.le.trans (Row.Sc.pow_le_P (p100 hi) (by decide)))
  rw [loss,loss,div_eq_mul_inv,←mul_inv]
  exact inv_anti₀ (mul_pos vp nz) (by exact_mod_cast price)

#print axioms menu_level
end ConcreteF.Windows.Regular
