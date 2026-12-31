import ObserveLineHit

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
structure Precision (s : Schedule N) (i m n M : ℕ) (e L : ℝ) : Prop where
  nonneg : 0 ≤ e
  unit : e ≤ 1
  msize : m ≤ s.B (i+1)
  nsize : n ≤ s.B (i+1)
  num : 12 ≤ e*m
  powers : 36*(m:ℝ)^3 ≤ e*(n+1:ℝ)
  count : 0 < M
  size : M ≤ s.B (i+1)
  price : Real.sqrt (M:ℝ)⁻¹ + 7*Real.sqrt e ≤ L
  depth : lineDepth (s.B (i+1))+2 ≤ s.request i

namespace Profiles
variable (p : Profiles C s i e)

include p in
theorem list_test (b : Precision s i m n M e L) (j : J) {h u l : RatFunc Ground}
    (t : Samples (C j).linear (C j).starred (C j).v (s.B (i+1)) M h u l) (a : Fin M) :
    t.shift a ∈ (C j).tests s i := by
  have step := (s.narrow i p.lt).trans (s.base i)
  have req := (E.grows (s.request i)).trans ((before _).trans step)
  have le := (width_cost ((s.big i).trans (s.base i))).2.2.trans (s.later i p.lt)
  have dep : lineDepth (s.B (i+1))+2 ≤ s.D (i+1)-1 := by have := b.depth; omega
  exact box_mono dep le_rfl (t.near a)

theorem repeated_cost (supp : supported C U) (norm : ∑ j, sqNorm T (C j).f ≤ 1)
    (b : Precision s i m n M e L) (rule : LineRule C U s i) {a : ℝ} (ha : 0 < a)
    (x y z : J → Fin 3) (same : ∀ j, x j = y j ∨ x j = z j ∨ y j = z j) :
    mass (density C U) (Fluct.collide a (p.atSlot U x 1) (p.atSlot U y 2)
      (p.atSlot U z 3)) ≤ 3*L^2/a^2 := by
  have ex (j : J) := ((p.p j).motion.2 i p.lt).2
  let t : Lists C (s.B (i+1)) M x y z := fun j => Classical.choice
    (triples (s.big _) (ex j).1 b.size ((ex j).2 (x j)) ((ex j).2 (y j))
      ((ex j).2 (z j)) (by rcases same j with e|e|e <;> simp [e]) (C j).starred)
  have obs (w : J → Fin 3) (c : Fin 4)
      (u : ∀ j, Samples (C j).linear (C j).starred (C j).v (s.B (i+1)) M
        ((C j).x (w j)) (t j).base (t j).dir) :=
    p.mean_rows supp norm b.nonneg b.unit b.msize b.nsize b.num b.powers
      (equalLaw_law b.count) (fun _ => le_rfl) (inv_nonneg.mpr (Nat.cast_nonneg _)) b.price
      (fun j => (w j,c)) (fun j => (u j).shift)
      (fun j => p.list_test b j (u j))
      (fun j _ _ ne => general_up ((u j).general _ _ ne) ((Nat.le_succ _).trans b.depth))
  exact Fluct.line_bound _ (density_nn C U) ha
    (obs x 1 (fun j => (t j).first)) (obs y 2 (fun j => (t j).second))
    (obs z 3 (fun j => (t j).third))
    (absent rule t (fun j => p.list_test b j (t j).first)
      (fun j => p.list_test b j (t j).second) (fun j => p.list_test b j (t j).third))

#print axioms repeated_cost
end Profiles
end ConcreteF.Windows.Observe
