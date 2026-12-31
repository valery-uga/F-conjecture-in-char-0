import ObserveRepeated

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

namespace Profiles
variable (p : Profiles C s i e)

theorem repeated (supp : supported C U) (norm : ∑ j, sqNorm T (C j).f ≤ 1)
    (b : Precision s i m n M e L) (rule : LineRule C U s i) {a : ℝ} (ha : 0 < a)
    (x y z : J → Fin 3) :
    Fluct.Repeated (density C U) a L (p.atSlot U x) (p.atSlot U y) (p.atSlot U z) := by
  have h := p.repeated_cost supp norm b rule ha
  exact ⟨h x x z (fun _ => .inl rfl), h x y x (fun _ => .inr (.inl rfl)),
    h y y z (fun _ => .inl rfl), h x y y (fun _ => .inr (.inr rfl)),
    h z y z (fun _ => .inr (.inl rfl)), h x z z (fun _ => .inr (.inr rfl))⟩

theorem compare_zero (supp : supported C U) (norm : ∑ j, sqNorm T (C j).f ≤ 1)
    (he : 0 ≤ e) {a : ℝ} (ha : 0 < a) (price : 200*(1+a⁻¹)*e ≤ a)
    (x : J → Fin 3) (c : Fin 4) :
    Fluct.Compare (density C U) (p.atSlot U x c)
      (fun b => color C U (fun j => (C j).x (x j)) b = c) a := by
  have zero (j) : (0:RatFunc Ground) ∈ (C j).tests s i :=
    zero_box (div_nonneg (s.ladder.nn (i+1)) (by norm_num))
  have eq : event C U (fun j => (x j,c)) (fun _ => 0) =
      (fun b => color C U (fun j => (C j).x (x j)) b = c) := by
    funext b
    simp only [event,add_zero]
  rw [←eq]
  exact p.compare supp norm he ha price (fun j => (x j,c)) (fun _ => 0) zero

theorem clear (supp : supported C U) (norm : ∑ j, sqNorm T (C j).f ≤ 1)
    (b : Precision s i m n M e L) (rule : LineRule C U s i)
    {a : ℝ} (ha : 0 < a) (price : 200*(1+a⁻¹)*e ≤ a) (hl : 18*L^2/a^2 ≤ a)
    (x y z : J → Fin 3)
    (six : mass (density C U) (Fluct.six (p.atSlot U x) (p.atSlot U y) (p.atSlot U z) a) ≤ a) :
    mass (density C U) (fun b => Fluct.actual (color C U (fun j => (C j).x (x j)))
      (color C U (fun j => (C j).x (y j))) (color C U (fun j => (C j).x (z j))) b ∧
      ¬ Fluct.ClearColors a (p.atSlot U x) (p.atSlot U y) (p.atSlot U z) b) ≤ 11*a :=
  Fluct.clean_estimate _ (density_nn _ _) ((density_total supp).trans_le norm) ha hl
    (p.normal x) (p.normal y) (p.normal z)
    (p.compare_zero supp norm b.nonneg ha price x 1) (p.compare_zero supp norm b.nonneg ha price y 2)
    (p.compare_zero supp norm b.nonneg ha price z 3) (p.repeated supp norm b rule ha x y z) six

#print axioms clear
end Profiles
end ConcreteF.Windows.Observe
