import ObserveDepth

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
variable {s r : Groundˣ} {t : Ground} {g : Posn Ground} {y h : RatFunc Ground}

theorem poly_depth (ha : C a ∈ opSet omegaK x) (hb : C b ∈ opSet omegaK x)
    (hc : C c ∈ opSet omegaK x) : poly a b c ∈ opSet omegaK (x+4) := by
  have X := opSet_X omegaK x
  rw [poly,pow_two]
  exact opSet_add (opSet_add
    (opSet_mul (opSet_mono _ (Nat.le_succ _) ha) (opSet_mul X X))
    (opSet_mono _ (by omega) (opSet_mul hb X))) (opSet_mono _ (by omega) hc)

theorem fix_depth (hs : C s.val ∈ opSet omegaK x) (ht : C t ∈ opSet omegaK x)
    (hr : C r.val ∈ opSet omegaK x) (hy : y ∈ opSet omegaK x) :
    small omegaK (x+x+4) (fixAt y s t r) := by
  have sub := sub_mem hs ht hy
  have cap := opSet_sub (opSet_mono _ (show x ≤ x+x+3 by omega) hy)
    (opSet_mul (opSet_mono _ (by omega) hr) sub)
  have le : x ≤ x+x+4 := by omega
  exact small_motion (opSet_mono _ le hs) (opSet_mono _ le ht) (opSet_mono _ le hr) cap

theorem conjugate_depth (hg : small omegaK x g) (hs : C s.val ∈ opSet omegaK x)
    (ht : C t ∈ opSet omegaK x) (hr : C r.val ∈ opSet omegaK x)
    (hy : y ∈ opSet omegaK x) :
    small omegaK (5*x+20) (g * fixAt y s t r * g⁻¹) :=
  ((hg.mul (fix_depth hs ht hr hy)).mul hg.inv).mono (by omega)

theorem delta_depth (hg : small omegaK x g) (hs : C s.val ∈ opSet omegaK x)
    (ht : C t ∈ opSet omegaK x) (ha : C a ∈ opSet omegaK x)
    (hh : h ∈ opSet omegaK x) :
    small omegaK (5*x+20) (translateAt g (C a * sub s t h)) := by
  have e := opSet_mul (opSet_mono _ (by omega : x ≤ x+x+2) ha) (sub_mem hs ht hh)
  exact ((hg.mul (small_translation e)).mul hg.inv).mono (by omega)

#print axioms conjugate_depth
#print axioms delta_depth
end ConcreteF.Windows.Observe
