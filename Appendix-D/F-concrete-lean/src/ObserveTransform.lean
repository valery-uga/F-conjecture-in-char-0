import ObserveNested

/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy
open RationalSections.LabelHeight (sub_const sub_var)
variable {r M : ℝ} {q : Groundˣ} {t l : Ground}

theorem transformed (q : Groundˣ) (t l a b c : Ground) :
    C l * LabelHeight.sub q t (poly a b c) =
      poly (l*(a*q.val^2)) (l*(2*a*q.val*t+b*q.val)) (l*(a*t^2+b*t+c)) := by
  simp only [poly,map_add,map_mul,map_pow,map_ofNat,sub_const,sub_var]
  ring

theorem three_caps (V : AbsoluteValue Ground ℝ)
    (hs : V q.val ≤ 2) (ht : V t ≤ 1)
    (ha : V a ≤ M) (hb : V b ≤ M) (hc : V c ≤ M) :
    V (a*q.val^2) ≤ 6*M ∧ V (2*a*q.val*t+b*q.val) ≤ 6*M ∧
      V (a*t^2+b*t+c) ≤ 6*M := by
  have hm := (V.nonneg _).trans ha
  have two : V (2:Ground) ≤ 2 := by simpa only [one_add_one_eq_two,map_one] using V.add_le 1 1
  have mul (u z : Ground) (A B : ℝ) (hu : V u ≤ A) (hz : V z ≤ B) : V (u*z) ≤ A*B := by
    rw [map_mul]
    exact mul_le_mul hu hz (V.nonneg _) ((V.nonneg _).trans hu)
  refine ⟨?_,?_,?_⟩
  · rw [pow_two]
    exact (mul _ _ _ _ ha (mul _ _ _ _ hs hs)).trans (by linarith only [hm])
  · refine (V.add_le _ _).trans ((add_le_add
      (mul _ _ _ _ (mul _ _ _ _ (mul _ _ _ _ two ha) hs) ht) (mul _ _ _ _ hb hs)).trans ?_)
    linarith only
  rw [pow_two]
  refine (V.add_le _ _).trans ((add_le_add
    ((V.add_le _ _).trans (add_le_add (mul _ _ _ _ ha (mul _ _ _ _ ht ht))
      (mul _ _ _ _ hb ht))) hc).trans ?_)
  linarith only [hm]

#print axioms three_caps
end ConcreteF.Windows.Observe
