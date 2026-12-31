import ObservePayment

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

theorem sum_depth {I : Type*} (S : Finset I) (z : I → Ground)
    (h : ∀ i, C (z i) ∈ opSet omegaK x) :
    C (∑ i ∈ S, z i) ∈ opSet omegaK (x+S.card) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,map_zero]; exact opSet_zero _ _
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,map_add,Finset.card_insert_of_notMem ha,←Nat.add_assoc]
    exact opSet_add (opSet_mono _ (Nat.le_add_right _ _) (h a)) ih

theorem coeff_depth {u y z : Ground}
    (ha : C a ∈ opSet omegaK x) (hb : C b ∈ opSet omegaK x) (hc : C c ∈ opSet omegaK x)
    (hu : C u ∈ opSet omegaK x) (hy : C y ∈ opSet omegaK x) (hz : C z ∈ opSet omegaK x) :
    C (coeff u y z a b c) ∈ opSet omegaK (x+5) := by
  simp only [coeff,map_div₀,map_sub,map_mul,map_add]
  have sy := opSet_mul (opSet_add hb hc) (opSet_mono _ (Nat.le_succ _) hy)
  have su := opSet_mul (opSet_mul hb hc) (opSet_mono _ (Nat.le_succ _) hu)
  have den := opSet_mul (opSet_sub ha hb) (opSet_sub ha hc)
  exact opSet_div (opSet_add (opSet_sub (opSet_mono _ (by omega) hz) sy)
    (opSet_mono _ (by omega) su)) (opSet_mono _ (by omega) den)

variable {m n : ℕ} {A : Type} {h : RatFunc Ground} {w : A → RatFunc Ground}

theorem word_depth (b : BasisData h w (Fin m))
    (hp : ∀ i, C (b.p i) ∈ opSet omegaK x)
    (hc : ∀ a, C (b.x a) ∈ opSet omegaK x ∧ C (b.y a) ∈ opSet omegaK x ∧
      C (b.z a) ∈ opSet omegaK x) (i : Fin m) (u : Draw A (Fin m) n) :
    C (total (b.parts i) u) ∈ opSet omegaK (x+5+m*(m*n)) := by
  have each (j : Fin m × Fin m × Fin n) :
      C ((u j).elim 0 (b.parts i j.1 j.2.1)) ∈ opSet omegaK (x+5) := by
    cases u j with
    | none => rw [Option.elim_none,map_zero]; exact opSet_zero _ _
    | some a => exact coeff_depth (hp _) (hp _) (hp _) (hc a).1 (hc a).2.1 (hc a).2.2
  simpa only [total,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using
    sum_depth Finset.univ _ each

#print axioms word_depth
end ConcreteF.Windows.Observe
