import ChildPrice

/-!
# The parent side as a base-dilation witness for the child

The threshold is fixed before the parent window is selected. The
result is for all parent regular certificates at the given depth and
each fixed good triple, with a single loss on that union.
-/
open scoped Classical
open ExplicitCurve (E P H)
open ConcreteF.Final ConcreteF.Windows ConcreteF.Physical ConcreteF.TriEnergy
open ConcreteF.JointWindow (UnitVector Near)
open ConcreteF.SecondChart (Good Bdd gT pole)
open ConcreteF.TriEnergy.Residual.FixedField (sites width sites_mono)
noncomputable section
namespace ConcreteF.Child
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {u p : ℕ} {x y z : Pt Ground}

theorem threeE (u : ℕ) : E (E (E u)) ≤ jump 2 u :=
  Price.budget (Price.budget (E_le_jump 0 _))

theorem max_price (u : ℕ) : H 6 ExplicitCurve.identity (E (E (E u))) ≤ jump 7 u := by
  rw [←jump_eq 6]
  exact ((jump 6).mono (threeE u)).trans (jump_comp (by decide) (by decide))

theorem parent_width (big : primeP ≤ u) (lo : E (E (E u)) ≤ p) :
    width (E p) ≤ Pencil.pencilWidth u p (Pencil.price u loss) (rate loss (initial u)) := by
  have q := parent_paid big
  have hp := q.range.big.trans lo
  have l := hp.trans (E.grows p)
  have one : 1 ≤ E p := primeP_prime.pos.trans_le l
  have a : E p ≤ 10*(E p)^6 :=
    (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide))
  have r : (E p:ℝ) ≤ 10*(E p:ℝ)^6 := by exact_mod_cast a
  have w : width (E p) ≤ (E p:ℝ)⁻¹ := by
    apply le_trans _ (inv_anti₀ (Nat.cast_pos.mpr one) r)
    rw [width,mul_inv]
    exact le_of_eq (by ring)
  exact w.trans (Pencil.width_paid q.range.degree (q.range.input.trans lo)
    (q.first.trans lo) (q.next.trans lo))

theorem output_depth (x : ℕ) (big : primeP ≤ x) :
    E x+1 ≤ H 2 ExplicitCurve.identity x := by
  have b := (Regular.p100 big).trans (E.grows _)
  have s : E x+1 ≤ P (E x) :=
    (Nat.add_le_add (le_refl _) (by decide : 1 ≤ 9)).trans (SecondChart.plus_nine b)
  exact s.trans ((P.mono (E_le_jump 1 _)).trans
    ((P_le_jump 1 _).trans (jump_twice 1 x) |>.trans_eq
      (congrArg (fun f : ExplicitCurve.Size => f x) (jump_eq 2))))

theorem parent (core : Core T) (big : primeP ≤ u) (room : jump 7 u ≤ actionDepth)
    (h : Good x y z) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z) :
    ∃ p, E (E u) ≤ p ∧ p ≤ jump 7 u ∧
    ∃ g : T.Point → ℝ, UnitVector T g ∧
      Near T g (fun r => gT h * base (pole x y z) r * (gT h)⁻¹) (sites p) (width p)
        (E p+1) (rate loss (initial u)) ∧
      mass T.wt (fun i => Cert (plane u) (T.colors i) ∧
        Signed.atCore T g i < initial u) ≤ loss := by
  have lim := max_price u
  have q := parent_paid big
  obtain ⟨c,ac,paid,g,good,all,cov⟩ :=
    Pencil.prepared ExplicitCurve.identity q core.tests core.expand (lim.trans room)
  have e : E c ≤ jump 7 u := ((H 2 ExplicitCurve.identity).grows _).trans (paid.trans lim)
  have m := Tree.threeLine_mem hx hy hz 0
  have data : Bdd omegaK (u+4) (sideC y z,sideM y z) := ⟨m.2.1,m.1⟩
  have motion := (all _ data).2
  have lower : E (E u) ≤ E c := (E.grows _).trans (ac.trans (E.grows _))
  have order := (q.range.big.trans ac).trans (E.grows _)
  refine ⟨E c,lower,e,g,good,?_,?_⟩
  · have j := motion.weaken (sites_mono (E.grows c)) (parent_width big ac)
      (output_depth (E c) order) le_rfl
    intro r hr
    change rootNorm T (TriEnergy.shift T (gT h * base (pole x y z) r * (gT h)⁻¹) g-g) ≤ _
    rw [chart_conj h r]
    exact j r hr
  exact le_trans (mass_mono T.wt_nn (fun i hi => ⟨hi.1,hi.2.trans_le
    (Regular.threshold_rate big le_rfl (loss_low big) ltop)⟩)) cov

#print axioms max_price
#print axioms parent_width
#print axioms parent
end ConcreteF.Child
