import TagDoubleBranch

/-! Sum over the good triples of the child plane using the same final family. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (Menu loss pos top count_at active good selected short frameOf)
open ConcreteF.Pencil (frame frameRow frame_mass frame_wt)
open ConcreteF.SecondChart (gT)
open ExplicitCurve (H E P Size count)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1105000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {h : RatFunc Ground} {p x b j : ℕ} {η : ℝ}
    {B : T.Active → Prop} {m : Posn Ground}

theorem pair_error (big : primeP ≤ p) (le : p ≤ x) :
    (Fintype.card (Menu p):ℝ)*(77*loss (jump 3 x)) ≤ loss x := by
  let u := jump 1 x
  have xu := (jump 1).grows x
  have a : 100 ≤ u := (p100 big).trans (le.trans xu)
  have h : 77 ≤ u := by omega
  have cost : Fintype.card (Menu p)*77*x ≤ jump 3 x := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (count_at big le) h) xu).trans ?_
    rw [←sq,←pow_succ]
    exact (Row.Sc.pow_le_P a (by decide)).trans
      ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))
  have good := primeP_prime.pos.trans_le (big.trans le)
  have hp : (0:ℝ) < x := Nat.cast_pos.mpr good
  have hq : (0:ℝ) < jump 3 x := Nat.cast_pos.mpr (good.trans_le ((jump 3).grows x))
  rw [loss,loss,←mul_assoc,←div_eq_mul_inv,←one_div,div_le_div_iff₀ hq hp,one_mul]
  exact_mod_cast cost

def doubleAfter (p : ℕ) := P (jump 135 (jump 140 (advance p)))

theorem named_double (core : Envelope T) (sm : small omegaK actionDepth m)
    (big : primeP ≤ p) (le : advance p ≤ b) (paid : b ≤ actionDepth)
    (sub : ∀ i, B i → Cert (plane p) (T.colors i))
    (hor : ∀ i, B i → childAt (frame T m) p (frameRow T m i))
    (lin : isSection h) (dir : h ∈ opSet omegaK p) (he : loss b ≤ η)
    (k : Menu p) :
    DoubleDelayed T (fun i => B i ∧ active (frame T m) k (frameRow T m i)) h 1105 b
      (secondLevel (advance p)) (77*loss (stage p)) η := by
  have pp := step_le big
  have up : p ≤ advance p := (Nat.le_add_right _ _).trans pp
  have hp := big.trans up
  have high : primeP ≤ stage p := big.trans ((jump 3).grows _)
  by_cases ok : good k
  · let A := fun i => B i ∧ active (frame T m) k (frameRow T m i) ∧
      LinearChild.shared (frame T m) (advance p) (frameOf k) (frameRow T m i)
    have inc (i) (e : A i) : bothAt (frame T m) (advance p) (gT ok) (frameRow T m i) := by
      have sh := e.2.2
      rw [selected k ok] at sh
      exact ⟨⟨(hor i e.1).1,sh.1⟩,e.2.1.2.normalized,sh.2⟩
    have d := double_branch core sm hp le_rfl le
      (by omega : p+7 ≤ advance p) ok (short _ le_rfl) (short _ le_rfl) (short _ le_rfl)
      (B:=A) (fun i e => (sub i e.1).mono (plane_mono up)) inc lin (opSet_mono _ up dir) he
    have bad := LinearChild.branch (core.charts.frame m sm) high ((jump 3).grows _)
      (jump_order (by decide : 104 ≤ 105) (stage p)) (le.trans paid) k
    rw [← frame_mass] at bad
    have slow : loss (advance p) ≤ loss (stage p) := WordEst.inv_mono (p100 high) ((jump 105).grows _)
    refine (d.enlarge (B:=fun i => B i ∧ active (frame T m) k (frameRow T m i))
      ((mass_mono T.wt_nn ?_).trans bad)).relax le_rfl (by linarith only [slow])
    exact fun _ e => ⟨e.1.2,fun yes => e.2 ⟨e.1.1,e.1.2,yes⟩⟩
  exact double_void (fun _ e => ok e.2.2.1) (mul_nonneg (by norm_num) (pos high).le)

theorem on_double (core : Envelope T) (sm : small omegaK actionDepth m)
    (big : primeP ≤ p) (le : advance p ≤ b) (paid : b ≤ actionDepth)
    (sub : ∀ i, B i → Cert (plane p) (T.colors i))
    (hor : ∀ i, B i → childAt (frame T m) p (frameRow T m i))
    (lin : isSection h) (dir : h ∈ opSet omegaK p) (he : loss b ≤ η) :
    DoubleDelayed T B h 1106 b (loss (doubleAfter p)) (loss p) η := by
  let _ := LinearChild.populated p
  have bound := (step_le big).trans (le.trans paid)
  have hi := big.trans ((Nat.le_add_right _ _).trans ((step_le big).trans le))
  have level : jump 1 p ≤ jump 135 (jump 140 (advance p)) := (jump_order (by decide : 1 ≤ 3) p).trans
    (((jump 105).grows _).trans (((jump 140).grows _).trans ((jump 135).grows _)))
  refine (double_collect (B:=B) (named_double core sm big le paid sub hor lin dir he)
    hi (menu_count big le_rfl le) ?_).relax (menu_level big le_rfl level) (pair_error big le_rfl)
  intro i wt hit
  obtain ⟨k,hk⟩ := LinearChild.choose (core.charts.frame m sm) bound (frameRow T m i)
    (by rwa [frame_wt]) (hor i hit).2
  exact ⟨k,hit,hk⟩

#print axioms on_double
end ConcreteF.Windows.Regular
