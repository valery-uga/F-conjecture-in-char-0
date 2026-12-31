import LinearChild

/-!
# Weak child certificate with loss 30/u

At a larger input E(u) the parent translation estimate can see
the threshold 1/(16u⁴) of the child base witness. The exceptional
mass tends to zero with the finite input u.
-/
open scoped Classical
open ExplicitCurve (E P)
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Windows ConcreteF.TriEnergy
open ConcreteF.SecondChart (Good Bdd gT pole)
open ConcreteF.JointWindow (UnitVector)
open ConcreteF.Child (baseDepth colorCase)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {u D : ℕ} {x y z : Pt Ground}

def mark (u : ℕ) := 1/(16*(u:ℝ)^4)

theorem mark_lower (big : primeP ≤ u) : (E u:ℝ)⁻¹ ≤ mark u := by
  have h := Regular.p100 big
  have p := primeP_prime.pos.trans_le big
  have cost : 16*u^4 ≤ E u :=
    (Nat.mul_le_mul_right _ (by omega : 16 ≤ u)).trans
      ((pow_succ' u 4).symm.le.trans
        ((Row.Sc.pow_le_P h (by decide)).trans (Budget.ground_le_E _)))
  have rp : (0:ℝ) < u := Nat.cast_pos.mpr p
  rw [mark,one_div]
  exact inv_anti₀ (by positivity) (by exact_mod_cast cost)

theorem named (core : Core T) (big : primeP ≤ u) (room : jump 103 u ≤ actionDepth)
    (h : Good x y z) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (p : Paint) :
    mass T.wt (fun i => Cert (plane u) (T.colors i) ∧
      colorCase T (gT h) (baseDepth (E u)) p i) ≤ loss u/2 + loss u := by
  have upper : jump 102 (E u) ≤ jump 103 u :=
    ((jump 102).mono (E_le_jump 0 _)).trans (jump_comp (by decide) (by decide))
  have sz := big.trans (E.grows _)
  have later : u+5 ≤ jump 100 (E u) :=
    (Nat.add_le_add_right (E.grows _) _).trans (Child.cheap_chart sz)
  have price := upper.trans room
  have cm := opSet_mono _ ((show u+3 ≤ u+5 by omega).trans later)
    (SecondChart.pole_mem hx hy hz)
  have lo := Regular.huge big
  obtain ⟨f,hf,r,n,low,dr⟩ := Child.Witness.obtain_base (u:=u) (by omega)
    ((Nat.le_add_right _ 5).trans later)
    ((SecondChart.small_gT h hx hy hz).mono later)
    ((Child.base_limit _).trans price) core.tests core.expand p
  have unit : UnitVector T f := ⟨hf,fun i => (r i).1,fun i => (r i).2,n⟩
  have p1 : mark u ≤ 1 := by
    have v : (1:ℝ) ≤ u := by exact_mod_cast primeP_prime.pos.trans_le big
    rw [mark,one_div]
    exact inv_le_one_of_one_le₀ (by linarith only [one_le_pow₀ v (n:=4)])
  have ex := Windows.Invariant.scaling_exclusion sz
    (WordEst.inv_mono (Regular.p100 big) (E.grows u)) (top big) (mark_lower big)
    p1 core.tests core.expand ((jump_order (by decide) _).trans price)
    (sideM y z) (sideC y z) unit
    (fun r hr => by rw [←Child.chart_conj h r]; exact dr _ _ cm hr)
  refine le_trans (mass_mono T.wt_nn ?_) (mass_or T.wt_nn low ex)
  rintro i ⟨cert,c⟩
  rcases lt_or_ge (f (row T T.core i)) (mark u) with a|b
  · exact .inl ⟨c,a⟩
  exact .inr ⟨cert.mono (plane_mono (E.grows _)),b⟩

theorem weak (core : Core T) (big : primeP ≤ u)
    (h : Good x y z) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (grow : jump 103 u ≤ D) (paid : D ≤ actionDepth) :
    mass T.wt (fun i => Cert (plane u) (T.colors i) ∧
      seen {0,1,RatFunc.X} (T.colors i ∘ gT h) ∧
      ¬ Weak (plane D) (T.colors i ∘ gT h)) ≤ 30*loss u := by
  have room := grow.trans paid
  have inc : baseDepth (E u) ≤ D := (Child.base_limit (E u)).trans
    ((((jump 102).mono (E_le_jump 0 _)).trans (jump_comp (by decide) (by decide))).trans grow)
  let F := fun p i => Cert (plane u) (T.colors i) ∧ colorCase T (gT h) (baseDepth (E u)) p i
  have horiz : mass T.wt (fun i => ∃ p, F p i) ≤ 9*loss u := by
    refine (mass_exists_le _ T.wt_nn F).trans
      ((Finset.sum_le_sum (fun p _ => named core big room h hx hy hz p)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have few : (Fintype.card Paint:ℝ) ≤ 6 := by exact_mod_cast Blocks.paint_card_le
    have a := pos big
    exact (mul_le_mul_of_nonneg_right few (by positivity : 0 ≤ loss u/2+loss u)).trans_eq (by ring)
  have n := nonhorizontal core big ((jump_order (by decide) _).trans room)
    h hx hy hz ((jump_order (by decide) _).trans grow)
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn horiz n).trans_eq (by ring))
  rintro i ⟨cert,see,fail⟩
  by_cases off : Child.off (T.colors i ∘ gT h) D
  · exact .inr ⟨cert,see,fun rep => fail (Child.positive le_rfl see off rep)⟩
  obtain ⟨p,q,r,s⟩ := Child.named see
  exact .inl ⟨p,cert,q,r,s,fun r' hr nc => Child.unpaint r s off _ (plane_mono inc hr) nc⟩

#print axioms weak
end ConcreteF.LinearChild
