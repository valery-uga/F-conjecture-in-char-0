import ObserveLineScale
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
variable {N : ℕ}
variable {T : Table Ground} {g : Posn Ground} {f : T.Point → ℝ} {δ : ℝ}
variable {B : ℕ} {h l : RatFunc Ground}

structure Samples (linear starred : Bool) (v : AllPlaces Ground) (B m : ℕ)
    (x base dir : RatFunc Ground) where
  shift : Fin m → RatFunc Ground
  scalar : Fin m → Ground
  eq : ∀ j, x + shift j = base + C (scalar j) * dir
  near : ∀ j, shift j ∈ box linear v (lineDepth B+2) ((B:ℝ)⁻¹/2)
  general : ∀ i j, i ≠ j → General linear starred (lineDepth B+1) (shift j - shift i)

theorem list_on_line (big : primeP ≤ B) (hv : v ∈ sites B) (hm : m ≤ B)
    {u xdir : RatFunc Ground} (a : Ground) (eq : l+u = h+C a*xdir)
    (short : u ∈ box linear v (lineDepth B) (E B:ℝ)⁻¹)
    (good : General linear starred (lineDepth B) xdir)
    (bound : xdir ∈ box linear v (lineDepth B) (2*scalarBound B+1)) :
    Nonempty (Samples linear starred v B m l h xdir) := by
  have be := E.grows B
  obtain ⟨f,inj,small⟩ := near_shifts (big.trans be) (hm.trans (be.trans (P.grows _)))
  have cap (j) := (small j).1
  refine ⟨⟨fun j => u+C (f j)*xdir,fun j => a+f j,?_,?_,?_⟩⟩
  · intro j
    rw [←add_assoc,eq,map_add]
    ring
  · intro j
    have t := box_scale bound (opSet_mono _ (Nat.le_add_right _ 2) (cap j))
      ((small j).2 _ (Residual.FixedField.sites_mono be hv)).le
    exact box_mono le_rfl (line_size big) (box_add (box_mono (Nat.le_succ _) le_rfl short) t)
  intro i j ne
  rw [add_sub_add_left_eq_sub,←sub_mul,←map_sub]
  exact general_scale good (sub_ne_zero.mpr (inj.ne ne.symm))
    (by rw [map_sub]; exact opSet_mono _ (Nat.le_succ _) (opSet_sub (cap j) (cap i)))

#print axioms list_on_line
end ConcreteF.Windows.Observe
