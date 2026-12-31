import FlatWindow

/-!
# Positive markers on the oblique side from 1 to X

The translation witness supplied by confinement is excluded at the
quadratic displacement. Thus the disputed rows now have witnesses
on the horizontal side and on one of the oblique sides.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.BranchGeometry
open ConcreteF.SecondChart (gT sec)
open ConcreteF.Child (loss)
open RatFunc (X)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1400000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

theorem opposite : ¬ runs (1:RatFunc Ground) (X-1) 0 := by
  rintro ⟨c,e⟩
  have h := congrArg (sub (1:Groundˣ) (1:Ground)) e
  simp only [map_zero,map_one,map_add,map_mul,map_sub,sub_const,sub_var,
    Units.val_one,one_mul] at h
  have u : RatFunc.C c = 0 := by linear_combination e - h
  rw [u,zero_mul,add_zero] at e
  exact zero_ne_one e

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)
    (p : b.scales.Draw) (j : TripleIndex) (k : Bool)

theorem flat_large : primeP ≤ b.flatDepth := b.start_large.trans ((jump 28).grows _)
theorem flat_copy : b.copyDepth ≤ b.flatDepth := ((jump 102).grows _).trans ((jump 28).grows _)

theorem flat_budget : FrameSide.budget b.flatDepth ≤ b.boardDepth :=
  (((jump 50002).mono b.flat_cap).trans
    (jump_comp (by decide : 50002 < 70000) (by decide : 10005 < 70000))).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem pivot_q :
    gT (b.scales.good p (pivot j k)) X - gT (b.scales.good p (pivot j k)) 1 =
      b.quadraticDir p j := by
  rw [b.pivot_fourth,SecondChart.gT_X,SecondChart.gT_one]
  cases k <;> rfl

variable {b p j}
namespace LineTest

variable (w : b.LineTest p j)

def found (k : Bool) (i : T.Active) :=
  w.ready k i ∧ Exit (plane (FrameSide.limit b.flatDepth)) (b.childColors p (pivot j k) i) 1 X

theorem find_q (core : Core T) (k : Bool) :
    mass T.wt (fun i => w.ready k i ∧ ¬w.found k i) ≤ 4*loss := by
  let m := gT (b.scales.good p (pivot j k))
  let u := b.flatDepth
  let t := FrameSide.early u
  have high := b.flat_large
  have st : Motions.small omegaK u m := (b.pivot_price p (pivot j k)).mono ((jump 28).grows _)
  obtain ⟨h0,h1,hx⟩ := Child.X_points u
  obtain ⟨v⟩ := FrameSide.get core high (b.flat_budget.trans b.lateReady.room)
    st h0 h1 hx opposite
  have t0 : E (E u) ≤ t := (Price.budget (E_le_jump 0 _)).trans (jump_order (by decide) _)
  have te : E t ≤ Support.pay u :=
    ((E_le_jump 10008 _).trans (jump_twice 10008 _)).trans (jump_order (by decide) _)
  have tt : primeP ≤ t := high.trans ((jump 10008).grows _)
  have top : (t:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le tt)
  have chosen : jump 12 t ≤ v.r :=
    (jump_comp (by decide : 12 < 40000) (by decide : 10008 < 40000)).trans v.lower
  have tests : jump 5 v.r ≤ b.boardDepth :=
    (jump_order (by decide : 5 ≤ 50000) _).trans (v.price.trans b.flat_budget)
  have dr := v.translate
  rw [b.pivot_q p j k] at dr
  have ex := b.exclude_quadratic p j core b.flat_copy (Child.loss_low high) Child.ltop t0
    le_rfl top chosen tests v.unit (dr.weaken (Finset.Subset.refl _) le_rfl
      (jump_order (by decide) _) (WordEst.inv_mono (Regular.p100 (tt.trans (E.grows _))) te))
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn v.large ex).trans_eq (by ring))
  rintro i ⟨hit,no⟩
  rcases lt_or_ge (v.f (row T T.core i)) (Support.level u) with low|up
  · exact .inl ⟨⟨SecondChart.Ordered.normalized hit.1.2,hit.2.2,
      fun exit => no ⟨hit,exit⟩⟩,low⟩
  exact .inr ⟨hit.1.1.2.1,hit.1.1.2.2.1,up⟩

#print axioms find_q
end LineTest
end ConcreteF.Windows.Second
