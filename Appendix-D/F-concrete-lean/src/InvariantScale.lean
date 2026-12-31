import InvariantScaleJoint
import RegularBound

/-!
# One invariant scaling exclusion for the regular event

For the requested loss β, first obtain the full additive witness
with exceptional mass β/2. Its coverage threshold fixes the smaller
threshold for clipping. The contracting dilation and all auxiliary
translations are chosen inside the resulting window, independently
of the center parameters of the scaling action.
-/
open scoped Classical
open ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice ConcreteF.Final ConcreteF.Physical
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.JointWindow (UnitVector Across)
noncomputable section
namespace ConcreteF.Windows.Invariant
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {u d : ℕ} {β τ : ℝ} {T : Table Ground} {f : T.Point → ℝ}

theorem room (big : primeP ≤ u) :
    H 6 ExplicitCurve.identity (E (frameSize (E (E u)))) ≤ jump 100 u := by
  have hi := big.trans (E.grows u)
  have cap : Regular.overhead (E u) ≤ jump 6 u :=
    (Regular.price hi).trans (((jump 5).mono (E_le_jump 0 u)).trans
      (jump_comp (by decide) (by decide)))
  rw [← jump_eq]
  exact ((jump 6).mono cap).trans (jump_comp (by decide) (by decide))

theorem half_rate (big : primeP ≤ u) (b : (u:ℝ)⁻¹ ≤ β) :
    (E u:ℝ)⁻¹ ≤ β/2 := by
  have lo := primeP_prime.two_le.trans big
  have bound : 2*u ≤ E u := ((Within.start lo lo).mul
    (Within.start lo (Nat.le_refl u))).pay (primeP_prime.pos.trans_le big)
  have p := budget_pos big
  have up : 2*(u:ℝ) ≤ E u := by exact_mod_cast bound
  refine (inv_anti₀ (by positivity) up).trans ?_
  rw [mul_inv,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right b (by norm_num)

theorem scaling_exclusion (big : primeP ≤ u)
    (b : (u:ℝ)⁻¹ ≤ β) (b1 : β ≤ 1)
    (q : (u:ℝ)⁻¹ ≤ τ) (_q1 : τ ≤ 1)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : jump 100 u ≤ d) (m c : Ground) (hf : UnitVector T f)
    (df : ∀ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK (jump 100 u) →
      rootNorm T (shift T (rowOp m c r) f - f) ≤ (jump 100 u:ℝ)⁻¹) :
    mass T.wt (fun i => Cert (plane u) (T.colors i) ∧ τ ≤ f (row T T.core i)) ≤ β := by
  let s := E (E u)
  let X := frameSize s
  have us : u ≤ s := (E.grows u).trans (E.grows _)
  have xs := frame_le s
  have bs := big.trans us
  have xp := frame_big bs
  have ub := (inv_pos.mpr (budget_pos big)).trans_le b
  have h0 := half_rate big b
  have h1 : β/2 ≤ 1 := by linarith only [b1]
  have sr : (s:ℝ)⁻¹ ≤ β/2 :=
    (inv_anti₀ (budget_pos (big.trans (E.grows u))) (Nat.cast_le.mpr (E.grows (E u)))).trans h0
  have tr : (s:ℝ)⁻¹ ≤ τ :=
    (inv_anti₀ (budget_pos big) (Nat.cast_le.mpr us)).trans q
  have xr : (X:ℝ)⁻¹ ≤ β/2 := (reciprocal_frame bs).trans sr
  have p := payment xp
  have a := Regular.full_payment big (us.trans xs) xr h1 p.1 p.2.1
  have depth := room big
  obtain ⟨w,aw,wd,g,hg,joint,cover⟩ := Pencil.prepared ExplicitCurve.identity a
    test expanded (depth.trans lim)
  have width := Pencil.width_paid a.range.degree (a.range.input.trans aw)
    (a.first.trans aw) (a.next.trans aw)
  have size : u+2 ≤ s := (Nat.succ_le_succ (succ_room big)).trans
    (succ_room (big.trans (E.grows u)))
  have labels : plane u ⊆ opSet omegaK s := (plane_depth u).trans (opSet_mono _ size)
  have large : frameSize s ≤ d :=
    (E.grows X).trans (((H 6 ExplicitCurve.identity).grows _).trans (depth.trans lim))
  have over := overlap bs sr h1 aw width (wd.trans depth) labels (plane_linear u)
    test expanded large (F := fun i => Cert (plane u) (T.colors i)) (fun _ h => h)
    m c hf hg df (TriEnergy.Pencil.axes joint).1
  let bad := fun i : T.Active => Cert (plane u) (T.colors i) ∧
    g (row T T.core i) < Pencil.threshold u (β/2)
  let both := fun i : T.Active => Cert (plane u) (T.colors i) ∧
    (s:ℝ)⁻¹ ≤ f (row T T.core i) ∧ (s:ℝ)⁻¹ ≤ g (row T T.core i)
  have threshold : (s:ℝ)⁻¹ ≤ Pencil.threshold u (β/2) :=
    Regular.threshold_rate big (E.grows u) h0 h1
  have includes (i : T.Active) (h : Cert (plane u) (T.colors i) ∧ τ ≤ f (row T T.core i)) :
      bad i ∨ both i := by
    rcases lt_or_ge (g (row T T.core i)) (Pencil.threshold u (β/2)) with low|high
    · exact .inl ⟨h.1,low⟩
    exact .inr ⟨h.1,tr.trans h.2,threshold.trans high⟩
  refine (mass_mono T.wt_nn includes).trans ((mass_union_le T.wt_nn bad both).trans ?_)
  have cut := add_le_add cover over
  exact cut.trans (by linarith only [ub])

#print axioms room
#print axioms scaling_exclusion
end ConcreteF.Windows.Invariant
