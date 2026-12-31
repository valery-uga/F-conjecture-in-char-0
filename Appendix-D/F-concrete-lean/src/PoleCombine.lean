import PoleRecur

/-! # A uniform translation along any linear section, for one ordered triangle -/
open scoped Classical
open ExplicitCurve (E H P Size)
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Windows ConcreteF.Physical
open ConcreteF.SecondChart (Bdd Good gT Ordered)
open ConcreteF.JointWindow (UnitVector Across Valid steps step budget)
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
noncomputable section
namespace ConcreteF.Windows.PoleWork
open ConcreteF.LinearChild (loss pos top params affordable valid scalar narrow shared joinLevel shift_left Window)
open RatFunc (C X)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {u t r : ℕ} {η : ℝ}
def pole := (1 : RatFunc Ground)/X

theorem combine (K : Size) (big : primeP ≤ u) (early : E u ≤ t) (low : E t ≤ r)
    (req : loss t ≤ η) (one : η ≤ 1) (a : Plane) (s : a.Short u)
    (parent : Window T u 1 r (H 5 K r) (loss u) (loss (E t)))
    (child : Window T u a.chart r (H 5 K r) (loss u) (loss (E t))) :
    ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion pole) (sites (E (E r))) (E (E r):ℝ)⁻¹ (K (E (E r))) (2*η) ∧
      mass T.wt (fun i => shared T u a.chart i ∧ f (row T T.core i) < joinLevel u) ≤
        3*loss u := by
  have hi := big.trans (E.grows _)
  have gt := hi.trans early
  have gr := gt.trans ((E.grows _).trans low)
  have good := valid big ((pos gt).trans_le req) one
  obtain ⟨drift,num⟩ := params gt good
    (WordEst.inv_mono (Regular.p100 big) ((E.grows _).trans early))
    (WordEst.inv_mono (Regular.p100 hi) early) req
  have len := num.trans low
  have pay := affordable K gr len
  let D := budget (loss u) (loss (E u)) η (K (E (E r)))
  have ur := (SecondChart.plus_nine (Regular.p100 big)).trans
    ((Budget.ground_le_E _).trans (early.trans ((E.grows _).trans low)))
  have le : u+4+5 ≤ D := ur.trans (((E.grows _).trans
    ((E.grows _).trans (K.grows _))).trans (Nat.le_add_right _ _))
  have sp : C (-a.a/a.b) ∈ opSet omegaK (u+8) := by
    rw [map_div₀,map_neg]
    exact opSet_mono _ (by omega : u+2 ≤ u+8) (opSet_div (opSet_neg s.a) (opSet_mono _ (Nat.le_succ _) s.b))
  have sq : C a.b⁻¹ ∈ opSet omegaK (u+8) := by
    rw [map_inv₀]
    exact opSet_mono _ (by omega : u+1 ≤ u+8) (opSet_inv s.b)
  have eq : C (-a.a/a.b)*1+C a.b⁻¹*a.dir = pole := by
    have non := (map_ne_zero C).mpr a.nz
    have vn : (X:RatFunc Ground) ≠ 0 := RatFunc.X_ne_zero
    rw [Plane.dir,map_div₀,map_neg,map_inv₀,pole]
    field_simp
    ring
  have large := big.trans (Nat.le_add_right u 4)
  have shrink := TriEnergy.Pencil.shrink_paid large ur (primeP_prime.pos.trans_le gr) le_rfl
    (le_refl ((r:ℝ)⁻¹))
  obtain ⟨f,uf,df,cf⟩ := parent
  obtain ⟨g,ug,dg,cg⟩ := child
  rw [shift_left _ rfl] at df
  rw [a.one,a.zero,add_sub_cancel_left] at dg
  have m1 := scalar large le sp (df.weaken (Finset.Subset.refl _) le_rfl pay drift)
  have m2 := scalar large le sq (dg.weaken (Finset.Subset.refl _) le_rfl pay drift)
  obtain ⟨v,unit,miss,move⟩ := JointWindow.sum_directions good
    (pos (gr.trans (E.grows _))) uf ug
    (m1.weaken (Finset.Subset.refl _) shrink le_rfl le_rfl)
    (m2.weaken (Finset.Subset.refl _) shrink le_rfl le_rfl)
  rw [eq] at move
  refine ⟨v,unit,move.weaken (sites_mono ((E.grows _).trans (E.grows _)))
    (LinearChild.narrow gr len) le_rfl le_rfl,?_⟩
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn cf
    (mass_or T.wt_nn cg miss.le)).trans_eq (by ring))
  rintro i ⟨⟨c1,c2⟩,lo⟩
  rcases lt_or_ge (f (row T T.core i)) (loss (E u)) with no|yes
  · exact .inl ⟨c1,no⟩
  rcases lt_or_ge (g (row T T.core i)) (loss (E u)) with no|yes'
  · exact .inr (.inl ⟨c2,no⟩)
  exact .inr (.inr ⟨yes',yes,lo⟩)

#print axioms combine
end ConcreteF.Windows.PoleWork
