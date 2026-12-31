import GeometryComplete

/-!
# Repeats in a child chart at arbitrarily small loss

To average over the choice of a parent triangle one needs a loss
depending on the size of that choice. The error in this module is
inversely proportional to the input size instead of a fixed dyadic
constant. It uses the same finite tests as the regular branch.
-/
open scoped Classical
open ExplicitCurve (E P H)
open RationalSections RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Windows ConcreteF.TriEnergy
open ConcreteF.Windows.Regular (Rate p100)
open ConcreteF.SecondChart (Good Bdd gT pole)
open ConcreteF.Child (initial rate reps prices)
open ConcreteF.TriEnergy.Residual.FixedField (sites width sites_mono)
open ConcreteF.JointWindow (UnitVector Near)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1350000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def loss (u : ℕ) := (u:ℝ)⁻¹

variable {T : Table Ground} {u D : ℕ} {x y z : Pt Ground}

theorem pos (big : primeP ≤ u) : 0 < loss u := WordEst.inv_pos_of (p100 big)

theorem top (big : primeP ≤ u) : loss u ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le big)

theorem plan (big : primeP ≤ u) :
    Pencil.Paid u (E (E (E u))) (loss u) (rate (loss u) (initial u)) := by
  have h := big.trans (E.grows _)
  have high := h.trans (E.grows _)
  have le := (E.grows u).trans (E.grows _)
  have l := p100 h
  have a := Rate.small h (WordEst.inv_mono (p100 big) (E.grows _))
  have e := (a.multiply (Rate.small h (le_refl _))).by_num (n:=4) 4
    (by norm_num) (by decide) (by omega)
  have dr : (E (E u):ℝ)⁻¹ ≤ rate (loss u) (initial u) := e.lower (by omega)
  have he : rate (loss u) (initial u) ≤ 1 := by
    unfold rate
    exact div_le_one_of_le₀ ((mul_le_one₀ (top big) (pos h).le (top h)).trans (by norm_num)) (by norm_num)
  exact Regular.full_payment big le (WordEst.inv_mono (p100 big) le)
    (top big) ((Rate.small high dr).grow (by decide)) he

theorem parent (core : Core T) (big : primeP ≤ u) (room : jump 7 u ≤ actionDepth)
    (h : Good x y z) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z) :
    ∃ p, E (E u) ≤ p ∧ p ≤ jump 7 u ∧
    ∃ g : T.Point → ℝ, UnitVector T g ∧
      Near T g (fun r => gT h * Child.base (pole x y z) r * (gT h)⁻¹) (sites p) (width p)
        (E p+1) (rate (loss u) (initial u)) ∧
      mass T.wt (fun i => Cert (plane u) (T.colors i) ∧
        Signed.atCore T g i < initial u) ≤ loss u := by
  have lim := Child.max_price u
  have q := plan big
  obtain ⟨c,ac,paid,g,good,all,cov⟩ :=
    Pencil.prepared ExplicitCurve.identity q core.tests core.expand (lim.trans room)
  have e : E c ≤ jump 7 u := ((H 2 ExplicitCurve.identity).grows _).trans (paid.trans lim)
  have motion := (all _ (FixedPencil.axis_small hy hz)).2
  have lower : E (E u) ≤ E c := (E.grows _).trans (ac.trans (E.grows _))
  have order := (q.range.big.trans ac).trans (E.grows _)
  have wid := Pencil.width_paid q.range.degree (q.range.input.trans ac)
    (q.first.trans ac) (q.next.trans ac)
  refine ⟨E c,lower,e,g,good,?_,?_⟩
  · have j := motion.weaken (sites_mono (E.grows c)) ((Second.width_step order).trans wid)
      (Child.output_depth (E c) order) le_rfl
    intro r hr
    change rootNorm T (TriEnergy.shift T (gT h * Child.base (pole x y z) r * (gT h)⁻¹) g-g) ≤ _
    rw [Child.chart_conj h r]
    exact j r hr
  exact le_trans (mass_mono T.wt_nn (fun _ hi => ⟨hi.1,hi.2.trans_le
    (Regular.threshold_rate big le_rfl (le_refl _) (top big))⟩)) cov

theorem nonhorizontal (core : Core T) (big : primeP ≤ u) (room : jump 24 u ≤ actionDepth)
    (h : Good x y z) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (inc : jump 24 u ≤ D) :
    mass T.wt (fun i => Cert (plane u) (T.colors i) ∧
      seen {0,1,RatFunc.X} (T.colors i ∘ gT h) ∧ ¬Child.repeatX (T.colors i ∘ gT h) D) ≤
      21*loss u := by
  obtain ⟨p,low,up,g,hg,dg,cov⟩ :=
    parent core big ((jump_order (by decide) _).trans room) h hy hz
  have h1 := big.trans (E.grows _)
  have high := h1.trans (E.grows _)
  have a := Child.level_limit u
  have cm := opSet_mono _ (show u+3 ≤ u+5 by omega) (SecondChart.pole_mem hx hy hz)
  obtain ⟨n,l,len,dr⟩ := prices h1 (Rate.small h1 (WordEst.inv_mono (p100 big) (E.grows _)))
    (top big) (Rate.small h1 (le_refl ((E u:ℝ)⁻¹)))
  have it : 0 < initial u := pos h1
  have fail := ChildSide.marker (high.trans a) (high.trans low) (Child.scalar_limit big)
    (pos big) (top big) it (n.trans (low.trans (P.grows _))) (l.trans (a.trans (P.grows _)))
    (len.trans a) (dr.trans (Nat.cast_le.mpr a)) h.pole_ne h.pole_ne_one cm
    (SecondChart.small_gT h hx hy hz) hg dg core.tests core.expand ((Child.side_limit big).trans room)
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn cov fail).trans_eq (by ring))
  rintro i ⟨cert,hit,no⟩
  rcases lt_or_ge (Signed.atCore T g i) (initial u) with lo|hi
  · exact .inl ⟨cert,lo⟩
  have colors := SecondChart.seen_three.mp hit
  have active : tricolor (T.colors i (gT h 0)) (T.colors i (gT h 1))
      (T.colors i (gT h RatFunc.X)) :=
    (by decide +kernel : ∀ a b c : Fin 4, ({a,b,c} : Finset (Fin 4)) = {1,2,3} →
      tricolor a b c) _ _ _ colors
  refine .inr ⟨active,fun r => no ?_,hi⟩
  obtain ⟨s,ne,mem,col⟩ := r
  exact ⟨s,ne,opSet_mono _ ((Child.marker_depth big up).trans inc) mem,col⟩

#print axioms nonhorizontal
end ConcreteF.LinearChild
