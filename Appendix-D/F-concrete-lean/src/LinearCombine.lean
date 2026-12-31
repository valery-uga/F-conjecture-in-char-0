import LinearPrice

/-! # A uniform translation along any linear section, for one ordered triangle -/
open scoped Classical
open ExplicitCurve (E H P Size)
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Windows ConcreteF.Physical
open ConcreteF.SecondChart (Bdd Good gT Ordered)
open ConcreteF.JointWindow (UnitVector Across Valid steps step budget)
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1300000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {b u t r : ℕ} {η : ℝ} {x y z : Pt Ground} {h : RatFunc Ground}

def joinLevel (u : ℕ) := JointWindow.level (loss u) (loss (E u))

def shared (T : Table Ground) (u : ℕ) (g : Posn Ground) (i : T.Active) :=
  Cert (plane u) (T.colors i) ∧ Cert (plane u) (T.colors i ∘ g)

theorem valid (big : primeP ≤ u) (tp : 0 < η) (t1 : η ≤ 1) :
    Valid (loss u) (loss (E u)) η :=
  ⟨pos big,top big,pos (big.trans (E.grows _)),top (big.trans (E.grows _)),tp,t1⟩

theorem combine (K : Size) (big : primeP ≤ u) (early : E u ≤ t) (low : E t ≤ r)
    (req : loss t ≤ η) (one : η ≤ 1)
    (a : Good x y z) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (lin : isSection h) (small : h ∈ opSet omegaK u)
    (parent : Window T u 1 r (H 5 K r) (loss u) (loss (E t)))
    (child : Window T u (gT a) r (H 5 K r) (loss u) (loss (E t))) :
    ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion h) (sites (E (E r))) (E (E r):ℝ)⁻¹ (K (E (E r))) (2*η) ∧
      mass T.wt (fun i => shared T u (gT a) i ∧ f (row T T.core i) < joinLevel u) ≤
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
  obtain ⟨p,q,sp,sq,eq⟩ := coordinates hy hz a.zy lin small
  have large := big.trans (Nat.le_add_right u 4)
  have shrink := TriEnergy.Pencil.shrink_paid large ur (primeP_prime.pos.trans_le gr) le_rfl
    (le_refl ((r:ℝ)⁻¹))
  obtain ⟨f,uf,df,cf⟩ := parent
  obtain ⟨g,ug,dg,cg⟩ := child
  rw [shift_left _ rfl] at df
  rw [shift_right a] at dg
  have m1 := scalar large le sp (df.weaken (Finset.Subset.refl _) le_rfl pay drift)
  have m2 := scalar large le sq (dg.weaken (Finset.Subset.refl _) le_rfl pay drift)
  obtain ⟨v,unit,miss,move⟩ := JointWindow.sum_directions good
    (pos (gr.trans (E.grows _))) uf ug
    (m1.weaken (Finset.Subset.refl _) shrink le_rfl le_rfl)
    (m2.weaken (Finset.Subset.refl _) shrink le_rfl le_rfl)
  rw [eq] at move
  refine ⟨v,unit,move.weaken (sites_mono ((E.grows _).trans (E.grows _)))
    (narrow gr len) le_rfl le_rfl,?_⟩
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn cf
    (mass_or T.wt_nn cg miss.le)).trans_eq (by ring))
  rintro i ⟨⟨c1,c2⟩,lo⟩
  rcases lt_or_ge (f (row T T.core i)) (loss (E u)) with no|yes
  · exact .inl ⟨c1,no⟩
  rcases lt_or_ge (g (row T T.core i)) (loss (E u)) with no|yes'
  · exact .inr (.inl ⟨c2,no⟩)
  exact .inr (.inr ⟨yes',yes,lo⟩)

#print axioms combine
end ConcreteF.LinearChild
