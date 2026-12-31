import ObserveHSetup

/-! The two horizontal experiments on their normalized charts. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe.Horizontal
set_option maxHeartbeats 850000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD


open RationalSections.Localization (placeNorm AllPlaces)
open ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ExplicitCurve (E)
variable {B m : ℕ} {v : AllPlaces Ground} {s : Ground} {star : Bool}
variable {N i M n H K : ℕ} {e a L : ℝ} {s : Schedule N}
    {T : Table Ground} {J : Type} [Fintype J] {D : J → Chart T}
    {U : Finset (Posn Ground)}

theorem Named.hit_at (h : Named D star) (p : Profiles D s i e)
    (r : Rates s i e a L m n M H K) (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (g : Grid (E (s.B (i+1))) M) (j : Fin M)
    (ft : ∀ k, test star (g.value j) - (D k).x 0 ∈ (D k).tests s i)
    (fl : ∀ k, left star (g.value j) - (D k).x 1 ∈ (D k).tests s i)
    (fr : ∀ k, right star (g.value j) - (D k).x 2 ∈ (D k).tests s i)
    (b : Rows T J U) (pos : 0 < density D U b) (named : eventAt D U star b)
    (yes : color D U (fun _ => left star (g.value j)) b = 2 ∨
        color D U (fun _ => right star (g.value j)) b = 3) :
    color D U (fun _ => test star (g.value j)) b ≠ 0 := by
  have ready := fun k => (p.p k).motion.2 i p.lt
  have law := (rules core within (fun k => (ready k).1) r.labels b pos).2
  have a (l) : (D b.1).x l ∈ opSet omegaK (s.D (i+1)+4) :=
    opSet_mono _ (Nat.add_le_add (s.base _) le_rfl) (((ready b.1).2.2 l).depth)
  have w (l : Fin 3) {y : RatFunc Ground} (hy : y - (D b.1).x l ∈ (D b.1).tests s i) :
      y ∈ opSet omegaK (s.D (i+1)+5) := by
    have mem : y - (D b.1).x l ∈ opSet omegaK (s.D (i+1)-1+4) := (Finset.mem_filter.mp hy).1
    simpa only [add_sub_cancel] using opSet_add (a l) (opSet_mono _ (by omega) mem)
  have anc (l) := opSet_mono omegaK (Nat.le_succ _) (a l)
  exact hit star law (g.ne j) (g.plus j) (g.minus j)
    (by simpa only [h.second] using anc 1) (by simpa only [h.third] using anc 2)
    (by simpa only [h.first] using anc 0) (w 1 (fl _)) (w 2 (fr _)) (w 0 (ft _))
    named.1 named.2.1 named.2.2 yes

#print axioms Named.hit_at
end ConcreteF.Windows.Observe.Horizontal
