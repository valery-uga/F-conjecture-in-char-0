import ObserveTransform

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

theorem in_box (hs : placeNorm v q.val ≤ 2) (ht : placeNorm v t ≤ 1)
    (ha : placeNorm v a ≤ M) (hb : placeNorm v b ≤ M) (hc : placeNorm v c ≤ M)
    (line : linear = true → a = 0) (hl : placeNorm v l * (6*M) ≤ r)
    (sa : C a ∈ opSet omegaK d) (sb : C b ∈ opSet omegaK d)
    (sc : C c ∈ opSet omegaK d) (sq : C q.val ∈ opSet omegaK d)
    (st : C t ∈ opSet omegaK d) (sl : C l ∈ opSet omegaK d) :
    C l * LabelHeight.sub q t (poly a b c) ∈ box linear v (d+5) r := by
  obtain ⟨h1,h2,h3⟩ := three_caps _ hs ht ha hb hc
  have mul (z : Ground) (h : placeNorm v z ≤ 6*M) : placeNorm v (l*z) ≤ r := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left h ((placeNorm v).nonneg _)).trans hl
  have fit (z : Ground) (h : C z ∈ opSet omegaK (d+4)) :
      C (l*z) ∈ opSet omegaK (d+5) := by
    rw [map_mul]
    exact opSet_mul (opSet_mono _ (Nat.le_add_right _ _) sl) h
  rw [transformed]
  refine mem_box.mpr ⟨_,_,_,rfl,fun e => by rw [line e,zero_mul,mul_zero],
    fit _ ?_,fit _ ?_,fit _ ?_,mul _ h1,mul _ h2,mul _ h3⟩
  · rw [pow_two,map_mul,map_mul]
    exact opSet_mono _ (by omega : d+2 ≤ d+4)
      (opSet_mul (opSet_mono _ (Nat.le_succ _) sa) (opSet_mul sq sq))
  · rw [map_add,map_mul,map_mul,map_mul C b]
    have p := opSet_mul (twice_depth sa) (opSet_mono _ (Nat.le_succ _) sq)
    exact opSet_add (opSet_mul p (opSet_mono _ (by omega) st))
      (opSet_mono _ (by omega) (opSet_mul sb sq))
  simp only [map_add,map_mul,pow_two]
  have p := opSet_mul (opSet_mono _ (Nat.le_succ _) sa) (opSet_mul st st)
  exact opSet_add (opSet_add p (opSet_mono _ (by omega) (opSet_mul sb st)))
    (opSet_mono _ (by omega) sc)

#print axioms in_box
end ConcreteF.Windows.Observe
