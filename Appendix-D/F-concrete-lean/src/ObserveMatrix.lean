import FluctuationMatrixDepth

/-! Depth of every matrix label including the extra common label. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Fluct
open RationalSections.FourShifts
open RatFunc (C)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {d n : ℕ} {z : Quartet Ground} {t : Quad Ground}

structure Bounded (d : ℕ) (z : Quartet Ground) : Prop where
  y : z.y ∈ opSet omegaK d
  h : z.h ∈ opSet omegaK d
  u : C z.u ∈ opSet omegaK d
  v : C z.v ∈ opSet omegaK d
  m : z.m ∈ opSet omegaK d

theorem Bounded.mono (a : Bounded d z) (le : d ≤ n) : Bounded n z :=
  ⟨opSet_mono _ le a.y,opSet_mono _ le a.h,opSet_mono _ le a.u,opSet_mono _ le a.v,opSet_mono _ le a.m⟩

theorem Bounded.perturb (a : Bounded d z) (ht : Small4 omegaK d t) :
    Bounded (d+2) (z.perturb t) := by
  obtain ⟨p,q,r,s⟩ := ht
  constructor <;> simp only [Quartet.perturb,map_add]
  · exact opSet_add (opSet_mono _ (Nat.le_succ _) a.y) (opSet_mul p a.h)
  · exact opSet_mono _ (Nat.le_add_right d 2) a.h
  · exact opSet_mono _ (Nat.le_succ _) (opSet_add a.u q)
  · exact opSet_mono _ (Nat.le_succ _) (opSet_add a.v r)
  exact opSet_add (opSet_mono _ (Nat.le_succ _) a.m) (opSet_mul s a.h)

theorem Bounded.covered (a : Bounded d z) {I : Type} {r : I → Ground}
    (hr : ∀ i, C (r i) ∈ opSet omegaK d) :
    z.covered (opSet omegaK (d+5)) r := by
  have u := opSet_mul a.u a.h
  have v := opSet_mul a.v a.h
  constructor
  · have m := opSet_div (opSet_mul u v) (opSet_mono _ (by omega) a.m)
    exact opSet_mono _ (Nat.le_succ _) (opSet_sub (opSet_mono _ (by omega) a.y) m)
  intro i
  have l := opSet_mul (opSet_mul (hr i) (hr i)) u
  have b := opSet_add (opSet_mono _ (by omega) a.y) l
  have c := opSet_div v (opSet_mono _ (by omega) (hr i))
  have p := opSet_add (opSet_mono _ (by omega) a.y) c
  have m := opSet_mul (hr i) a.m
  simp only [Quartet.row,RationalSections.FourShifts.first,RationalSections.FourShifts.second,RationalSections.FourShifts.third,pow_two]
  exact ⟨opSet_mono _ (by omega : d+3 ≤ d+5) b,opSet_mono _ (by omega : d+3 ≤ d+5) p,
    opSet_add (opSet_add b (opSet_mono _ (by omega) c)) (opSet_mono _ (by omega) m)⟩

#print axioms Bounded.covered
end ConcreteF.Windows.Observe
