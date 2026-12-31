import ReturnWidth

/-! Budget for the two plane radii, the observation threshold and the sample error. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.SecondChart (Good Bdd sec gT)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E H P Size)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Horizontal
variable {T : Table Ground} {p u b s r w x n d v j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {F : Face}
    {a y c : Pt Ground} {h : Good a y c} {K : Size}


def coreRadius (p : ℕ) := jump 110 p
def outerRadius (p : ℕ) := jump 120 p
def observerLevel (p : ℕ) := levelAt (outerRadius p)
def observationTime (p : ℕ) := jump 1000 (observerLevel p)
def observationStart (r : ℕ) := jump 1120 r

theorem plane_budget (big : primeP ≤ p) :
    p ≤ coreRadius p ∧ coreRadius p + 18 ≤ outerRadius p ∧
    fine p ≤ observerLevel p ∧ observerLevel p ≤ jump 620 p ∧
    486*loss (outerRadius p) + 32*loss (jump 30 p) ≤ loss (fine p) := by
  have hi := big.trans ((jump 110).grows _)
  have large := p100 hi
  have e : coreRadius p + 18 ≤ P (coreRadius p) :=
    (show jump 110 p + 18 ≤ 10*jump 110 p*jump 110 p by
      have m := Nat.mul_le_mul_left (10*jump 110 p) large
      omega).trans (WordEst.extra large)
  have a := (jump_order (by decide : 20 ≤ 120) p).trans (((jump 610).grows _).trans
    ((E.grows _).trans (E.grows _)))
  have b : jump 610 (outerRadius p) ≤ jump 611 p := jump_comp (by decide) (by decide)
  have c := (Price.budget (Price.budget b)).trans (jump_order (by decide : 613 ≤ 620) p)
  have hp := big.trans ((jump 20).grows _)
  have k : 518*loss (jump 30 p) ≤ loss (fine p) := by
    have sz : 518 ≤ jump 20 p := (by decide : 518 ≤ 10^9).trans (huge hp)
    simpa only [Nat.cast_ofNat,fine] using multiplied_inv hp sz
      ((P_le_jump 20 _).trans ((jump_twice 20 p).trans (jump_order (by decide : 21 ≤ 30) p)))
  have l : loss (outerRadius p) ≤ loss (jump 30 p) :=
    WordEst.inv_mono (p100 (big.trans ((jump 30).grows _))) (jump_order (by decide : 30 ≤ 120) _)
  exact ⟨(jump 110).grows _,e.trans ((P_le_jump 0 _).trans
    (jump_comp (by decide : 0 < 120) (by decide : 110 < 120))),a,c,by linarith only [l,k]⟩

theorem observation_budget (big : primeP ≤ p) (pr : p ≤ r) :
    jump 1100 (outerRadius p) ≤ observationStart r ∧
    E (observationTime p) ≤ observationStart r ∧
    4*loss (observationStart r) ≤ Counts.error (observationTime p) / 100 := by
  obtain ⟨_,_,qw,ww,_⟩ := plane_budget big
  have wt := ((jump 1000).mono ww).trans
    (jump_comp (by decide : 1000 < 1001) (by decide : 620 < 1001))
  have a : E (observationTime p) ≤ jump 1002 p := Price.budget wt
  have b : P (E (observationTime p)) ≤ observationStart r :=
    (P_le_jump 0 _).trans (((jump 0).mono a).trans
      ((jump_comp (by decide : 0 < 1120) (by decide : 1002 < 1120)).trans ((jump 1120).mono pr)))
  have bt : primeP ≤ observationTime p :=
    big.trans (((jump 20).grows _).trans (qw.trans ((jump 1000).grows _)))
  have he := bt.trans (E.grows _)
  have hi : 400 ≤ E (observationTime p) := (by decide : 400 ≤ 10^9).trans (huge he)
  have cost : 400*loss (observationStart r) ≤ loss (E (observationTime p)) := by
    simpa only [Nat.cast_ofNat] using multiplied_inv he hi b
  have grow := (Counts.order bt).1.trans (Counts.bounds bt).2.2.2
  have rate : loss (E (observationTime p)) ≤ Counts.error (observationTime p) :=
    WordEst.inv_mono (p100 (bt.trans grow)) (Counts.paid bt).2.2.1
  exact ⟨(jump_comp (by decide : 1100 < 1120) (by decide : 120 < 1120)).trans
    ((jump 1120).mono pr),(P.grows _).trans b,by linarith only [cost,rate]⟩

#print axioms observation_budget
end ConcreteF.Windows.Observe

