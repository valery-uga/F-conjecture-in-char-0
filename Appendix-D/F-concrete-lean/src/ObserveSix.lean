import ObserveColumn

/-! The finite measure on the disjoint union of charts used by Note P. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {J : Type} [Fintype J]
    {C : J → Chart T} {U : Finset (Posn Ground)} {i N : ℕ} {s : Schedule N} {e : ℝ}
open ConcreteF.TriEnergy.Tree (equalLaw_law)
open ExplicitCurve (E)
variable {m n M : ℕ} {L : ℝ}
open RationalSections.FourShifts
open Fluct (Quartet)
variable {H K : ℕ}

namespace Experiment
variable (D : Experiment J H M)

structure Valid (C : J → Chart T) (s : Schedule N) (i K : ℕ) (x y z : J → Fin 3) : Prop where
  nz : ∀ j a, D.r j a ≠ 0
  inj : ∀ j, Function.Injective (D.r j)
  nonzero : ∀ j (t : Fluct.Draw (Fin H) (Fin M) K),
    ((D.z j).perturb (Fluct.delta D.r D.u j t)).m ≠ 0
  first : D.Fits C s i K x Prod.fst Prod.fst
  second : D.Fits C s i K y (fun a => a.2.1) (fun a => a.2.1)
  third : D.Fits C s i K z (fun a => a.2.2) (fun a => a.2.2)

def Rule (C : J → Chart T) (U : Finset (Posn Ground)) (K : ℕ) :=
  ∀ b : Rows T J U, 0 < density C U b →
    ∃ S : Finset (RatFunc Ground), QuartetsOn S (localColor C U b) ∧
      ∀ t : Fluct.Draw (Fin H) (Fin M) K,
      ((D.z b.1).perturb (Fluct.delta D.r D.u b.1 t)).covered S (D.r b.1)

theorem six (p : Profiles C s i e) (supp : supported C U) (norm : ∑ j, sqNorm T (C j).f ≤ 1)
    (b : Precision s i m n M e L) (x y z : J → Fin 3)
    (fit : D.Valid C s i K x y z) (rule : D.Rule C U K)
    {a : ℝ} (ha : 0 < a) (hH : 4 ≤ H) (hk : 0 < K)
    (hm : 100 ≤ (H:ℝ)*a^7) (hn : 80*(H:ℝ)^3 ≤ K)
    (hl : 0 ≤ L) (tiny : L ≤ 1/(100*(H:ℝ)^3)) :
    mass (density C U) (Fluct.six (p.atSlot U x) (p.atSlot U y) (p.atSlot U z) a) < a := by
  let S := fun y : Rows T J U => if h : 0 < density C U y then (rule y h).choose else ∅
  refine Fluct.six_profiles _ (density_nn C U) ((density_total supp).trans_le norm) hk
    _ (equalLaw_law b.count) (fun y => D.u y.1) (fun y => D.r y.1)
    (fun y => fit.nz y.1) (fun y => fit.inj y.1) (by rwa [Fintype.card_fin])
    (fun y => D.z y.1) (localColor C U) S ?_ (fun y _ => fit.nonzero y.1) ?_
    _ _ _ ha (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hl (by rwa [Fintype.card_fin])
    (D.column p supp norm b x _ _ fit.first) (D.column p supp norm b y _ _ fit.second)
    (D.column p supp norm b z _ _ fit.third)
  · intro y h
    simpa only [S,dif_pos h] using (rule y h).choose_spec.1
  intro y h t
  rw [show S y = _ from dif_pos h]
  exact (rule y h).choose_spec.2 t

#print axioms six
end Experiment
end ConcreteF.Windows.Observe
