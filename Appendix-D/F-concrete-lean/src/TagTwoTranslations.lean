import TagDoubleMenu

/-! A localized translation family on an arbitrary regular event, with no
assumed horizontal triple in the original chart. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (Menu loss pos top count_at active good selected short frameOf)
open ConcreteF.Pencil (frame frameRow frame_colors)
open ConcreteF.SecondChart (gT)
open ExplicitCurve (H E P Size count)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1105000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {h : RatFunc Ground} {p x b : ℕ} {η : ℝ}

def dualThreshold (x : ℕ) := loss (P (doubleAfter (advance x)))

theorem double_parent (core : Envelope T) (big : primeP ≤ p) (le : p ≤ x)
    (early : advance (advance x) ≤ b) (paid : b ≤ actionDepth)
    (lin : isSection h) (dir : h ∈ opSet omegaK x) (he : loss b ≤ η)
    (k : Menu p) :
    DoubleDelayed T (active T k) h 1106 b (loss (doubleAfter (advance x))) (77*loss (stage x)) η := by
  have hi := big.trans le
  have deep := step_le hi
  have up : x ≤ advance x := (Nat.le_add_right _ _).trans deep
  have hp := hi.trans up
  have high : primeP ≤ stage x := hi.trans ((jump 3).grows _)
  have cap : advance x ≤ actionDepth := (Nat.le_add_right _ _).trans
    ((step_le hp).trans (early.trans paid))
  let A := fun i => active T k i ∧ LinearChild.shared T (advance x) (frameOf k) i
  have inside (i) (e : A i) : childAt (frame T (frameOf k)) (advance x)
      (frameRow T (frameOf k) i) := by
    have eq : (frame T (frameOf k)).colors (frameRow T (frameOf k) i) = T.colors i ∘ frameOf k :=
      funext (frame_colors T (frameOf k) i)
    unfold childAt
    rw [eq]
    refine ⟨?_,e.2.2⟩
    rw [selected k e.1.2.1]
    exact e.1.2.normalized
  have sm : small omegaK actionDepth (frameOf k) :=
    LinearChild.charts ((by omega : p+5 ≤ advance x).trans cap) (some k)
  have d := on_double core sm hp early paid (B:=A) (fun _ e => e.2.1) inside lin
    (opSet_mono _ up dir) he
  have bad := LinearChild.branch core.charts.core high (le.trans ((jump 3).grows _))
    (jump_order (by decide : 104 ≤ 105) (stage x)) cap k
  have slow : loss (advance x) ≤ loss (stage x) := WordEst.inv_mono (p100 high) ((jump 105).grows _)
  have nn := pos high
  refine (d.enlarge (B:=active T k) ((mass_mono T.wt_nn ?_).trans bad)).relax le_rfl
    (by linarith only [slow,nn])
  exact fun _ e => ⟨e.1,fun yes => e.2 ⟨e.1,yes⟩⟩

theorem two_translations (core : Envelope T) (big : primeP ≤ p) (le : p ≤ x)
    (early : advance (advance x) ≤ b) (paid : b ≤ actionDepth)
    (lin : isSection h) (dir : h ∈ opSet omegaK x) (he : loss b ≤ η) :
    DoubleDelayed T (fun i => Cert (plane p) (T.colors i)) h 1107 b (dualThreshold x) (loss x) η := by
  let _ := LinearChild.populated p
  have hi := big.trans le
  have d := step_le hi
  have up : x ≤ advance x := (Nat.le_add_right _ _).trans d
  have nxt := step_le (hi.trans up)
  have eb : advance x ≤ b := (Nat.le_add_right _ _).trans (nxt.trans early)
  have level : jump 1 x ≤ doubleAfter (advance x) :=
    (jump_order (by decide : 1 ≤ 3) x).trans (((jump 105).grows _).trans
      (((Nat.le_add_right _ _).trans nxt).trans (((jump 140).grows _).trans (((jump 135).grows _).trans (P.grows _)))))
  refine (double_collect (B:=fun i => Cert (plane p) (T.colors i))
    (double_parent core big le early paid lin dir he)
    (hi.trans (up.trans eb)) (menu_count big le eb) ?_).relax (menu_level big le level)
      (pair_error big le)
  exact LinearChild.choose core.charts.core ((Nat.add_le_add_right le 9).trans (d.trans (eb.trans paid)))

#print axioms two_translations
end ConcreteF.Windows.Regular
