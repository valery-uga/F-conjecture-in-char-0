import FRPoleResidues

/-!
# The two anchor gaps

Each coloring is tested on both normalized lines, with the same shift law
for all poles. The discrepancy bounds are pointwise in the shift. Averaging
over shifts before Markov's inequality avoids a factor for the support size.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final.PoleData

variable {R k J I : Type*} [CommRing R] [Fintype R] [Field k]
  [Fintype J] [Fintype I]

/-- X(s) is the event that the point of parameter s on the chosen
line has the color observed at t. -/
def gap (P : PoleData R k J) (ξ : k) (X : k → Prop) : Prop :=
  (1:ℝ)/2 < P.mean ξ (fun x => flag (X x)) 1 - P.mean ξ (fun x => flag (X x)) 0

theorem anchor_bound (P : PoleData R k J) (ξ : k) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (E : I → Prop) (X : I → k → Prop) {e₀ e₁ : ℝ}
    (atZero : ∀ u, mass w (fun i => E i ∧ X i (P.shift ξ u)) ≤ e₀)
    (atOne : ∀ u, mass w (fun i => E i ∧ ¬X i (1 + P.shift ξ u)) ≤ e₁) :
    mass w (fun i => E i ∧ ¬P.gap ξ (X i)) ≤ 2 * (e₀ + e₁) := by
  let hN : NeZero (4 * Fintype.card R) := ⟨(Nat.mul_pos (by decide) Fintype.card_pos).ne'⟩
  let A := fun (i : I) (u : Word R J) => E i ∧ X i (P.shift ξ u)
  let B := fun (i : I) (u : Word R J) => E i ∧ ¬X i (1 + P.shift ξ u)
  have a : wgt w (fun i => prob (A i)) ≤ e₀ := by
    rw [mass_expect]
    exact Finset.expect_le Finset.univ_nonempty (fun x _ => atZero x)
  have b : wgt w (fun i => prob (B i)) ≤ e₁ := by
    rw [mass_expect]
    exact Finset.expect_le Finset.univ_nonempty (fun x _ => atOne x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 2))
  rw [← wgt_add, ← mul_wgt]
  apply wgt_mono hw (f := fun i => flag (E i ∧ ¬P.gap ξ (X i)))
  intro i
  by_cases bad : E i ∧ ¬P.gap ξ (X i)
  · rw [flag_true bad]
    have ha : prob (A i) = P.mean ξ (fun x => flag (X i x)) 0 := by
      simp only [prob,A,bad.1,true_and,mean,P.b0,zero_add]
    have hb : prob (B i) = 1 - P.mean ξ (fun x => flag (X i x)) 1 := by
      simp only [prob,B,bad.1,true_and,mean,P.b1,flag_not,
        Finset.expect_sub_distrib,Fintype.expect_const]
    rw [ha,hb]
    have h := not_lt.mp bad.2
    linarith
  rw [flag_false bad]
  exact mul_nonneg (by norm_num) (add_nonneg (prob_nn _) (prob_nn _))

def lowColors {Y : Type*} (v : Y → R) (good : Bool → Y → Prop) (θ : ℝ) : Prop :=
  ∀ z, prob (fun r => ∃ y, good z y ∧ v y = r) < θ

def endpoint (R : Type*) [Zero R] [One R] (z : Bool) : R := if z then 1 else 0

variable {C B Y : Type*} [Fintype B]

/-- Outside the sparse part and one exceptional mass, at most 1/θ
first residues can pass the finite tests. The two lines may have
different error budgets. No error is repeated for different poles. -/
theorem residue_exceptions (P : PoleData R k J) (ξ : k)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (E : I → Prop) (X : I → Bool → k → Prop)
    (e₀ e₁ : Bool → ℝ)
    (atZero : ∀ z u, mass w (fun i => E i ∧ X i z (P.shift ξ u)) ≤ e₀ z)
    (atOne : ∀ z u, mass w (fun i => E i ∧ ¬X i z (1 + P.shift ξ u)) ≤ e₁ z)
    (c : C → R) (res : C → B) (pass : I → C → Prop)
    (hc : ∀ t z, IsUnit (c t - endpoint R z))
    (diff : ∀ t t', res t ≠ res t' → IsUnit (c t-c t'))
    (v : Y → R) (good : I → Bool → Y → Prop)
    (tested : ∀ i, E i → ∀ z t, pass i t → ∀ y, good i z y → ∃ j,
      P.step j = Ring.inverse (c t - endpoint R z) * (v y - (1 - endpoint R z)) ∧
        P.passes ξ (fun s => flag (X i z s)) j)
    {θ : ℝ} (hθ : 0 < θ) :
    mass w (fun i => E i ∧ 1/θ < ((residueSet res (pass i)).card : ℝ)) ≤
      mass w (fun i => E i ∧ lowColors v (good i) θ) +
        2 * (e₀ false + e₁ false) + 2 * (e₀ true + e₁ true) := by
  let S (i : I) := E i ∧ lowColors v (good i) θ
  let G (z : Bool) (i : I) := E i ∧ ¬P.gap ξ (X i z)
  have bound (z : Bool) : mass w (G z) ≤ 2 * (e₀ z + e₁ z) :=
    P.anchor_bound ξ w hw E (fun i => X i z) (atZero z) (atOne z)
  refine le_trans ?_ (le_trans (mass_union_le hw (fun i => S i ∨ G false i) (G true))
    (add_le_add ((mass_union_le hw S (G false)).trans (add_le_add le_rfl (bound false))) (bound true)))
  apply mass_mono hw
  rintro i ⟨hi,large⟩
  by_cases hs : lowColors v (good i) θ
  · exact Or.inl (Or.inl ⟨hi,hs⟩)
  unfold lowColors at hs
  push Not at hs
  obtain ⟨z, hz⟩ := hs
  have ng : ¬P.gap ξ (X i z) := by
    intro g
    exact large.not_ge (endpoint_count P ξ (fun s => flag (X i z s)) (fun _ => flag_nn _)
      (fun _ => flag_le _) g c res (pass i) (endpoint R z) (1-endpoint R z)
      (fun t => hc t z) diff v (good i z) (tested i hi z) hθ hz)
  cases z with
  | false => exact Or.inl (Or.inr ⟨hi, ng⟩)
  | true => exact Or.inr ⟨hi, ng⟩

#print axioms anchor_bound
#print axioms residue_exceptions
end ConcreteF.Final.PoleData
