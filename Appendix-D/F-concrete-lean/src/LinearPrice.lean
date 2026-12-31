import LinearDirection

/-! # Arithmetic cost of simultaneous linear translations -/
open scoped Classical
open ExplicitCurve (E H P Size)
open ConcreteF.CRT ConcreteF.Windows
open ConcreteF.JointWindow (Valid steps step budget shrink)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {u r t : ℕ} {α τ η : ℝ}

theorem affordable (K : Size) (big : primeP ≤ r) (len : steps α τ η ≤ r) :
    budget α τ η (K (E (E r))) + 1 ≤ H 5 K r := by
  have p := Regular.p100 big
  have a : E (E r) ≤ H 1 K r :=
    ((E.mono (Pencil.E_size K 0 r)).trans (Pencil.E_size K 0 _)).trans
      (Pencil.twice_size K 0 _)
  have b : K (E (E r)) ≤ H 2 K r :=
    ((K.mono a).trans (ExplicitCurve.pays_call (H 1) K _)).trans
      (Pencil.twice_size K 1 r)
  have l := (H 2 K).grows r
  have le : budget α τ η (K (E (E r))) + 1 ≤ 4*H 2 K r+40 := by
    unfold budget JointWindow.cost
    omega
  exact le.trans ((RayStage.fit (p.trans l)).trans ((Budget.ground_le_E _).trans
    ((Pencil.E_size K 2 _).trans ((Pencil.twice_size K 2 _).trans
      (ExplicitCurve.levels_mono (by decide) K r)))))

theorem narrow (big : primeP ≤ r) (len : steps α τ η ≤ r) :
    (E (E r):ℝ)⁻¹ ≤ shrink α τ η (E r:ℝ)⁻¹ := by
  have cap := (Regular.p100 big).trans (E.grows _)
  have h := Within.start (show 2 ≤ E r by omega) (le_refl _)
  have m := ((h.weaken (by omega : 4 ≤ E r)).mul
    ((h.weaken (by omega : 2 ≤ E r)).pow (h.weaken (len.trans (E.grows _))))).mul h
  have le : 4*2^steps α τ η*E r ≤ E (E r) := m.pay (by omega)
  have pos : 0 < 4*2^steps α τ η*E r := by positivity
  refine (inv_anti₀ (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr le)).trans_eq ?_
  rw [shrink,JointWindow.inner,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
    Nat.cast_ofNat,mul_inv,div_eq_mul_inv,mul_comm]

theorem params (big : primeP ≤ t) (h : Valid α τ η)
    (hl : loss t ≤ α) (tl : loss t ≤ τ) (el : loss t ≤ η) :
    loss (E t) ≤ 4*step α τ η ∧ steps α τ η ≤ E t := by
  obtain ⟨price,c⟩ := ObliqueMixed.rates big h hl tl el
  exact ⟨price.trans ((pow_le_of_le_one h.step_pos.le h.step_unit (by decide : (2:ℕ) ≠ 0)).trans
    (by linarith only [h.step_pos])),c⟩

theorem ceiling (big : primeP ≤ u) :
    0 < loss u ∧ loss u ≤ 1 := ⟨pos big,top big⟩

#print axioms affordable
#print axioms narrow
end ConcreteF.LinearChild
