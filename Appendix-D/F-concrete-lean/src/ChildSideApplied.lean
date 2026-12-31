import ChildSide
import ChildParent
import ChildRoom

/-! # Nonhorizontal markers at the explicit depth of the child construction -/
open scoped Classical
open ExplicitCurve (E P)
open RationalSections RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Windows ConcreteF.TriEnergy
open ConcreteF.SecondChart (Good Bdd gT pole)
open ConcreteF.Child
noncomputable section
namespace ConcreteF.ChildSide
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {u D : ℕ} {x y z : Pt Ground}

theorem nonhorizontal (core : Core T) (big : primeP ≤ u) (room : jump 24 u ≤ actionDepth)
    (h : Good x y z) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (inc : jump 24 u ≤ D) :
    mass T.wt (fun i => Cert (plane u) (T.colors i) ∧
      seen {0,1,RatFunc.X} (T.colors i ∘ gT h) ∧ ¬repeatX (T.colors i ∘ gT h) D) ≤
      21*loss := by
  obtain ⟨p,low,up,g,hg,dg,cov⟩ :=
    parent core big ((jump_order (by decide) _).trans room) h hx hy hz
  have high := (big.trans (E.grows _)).trans (E.grows _)
  have a := level_limit u
  have cm := opSet_mono _ (show u+3 ≤ u+5 by omega) (SecondChart.pole_mem hx hy hz)
  obtain ⟨n,l,len,dr⟩ := exact_prices big
  have it : 0 < initial u :=
    inv_pos.mpr (Nat.cast_pos.mpr (primeP_prime.pos.trans_le (big.trans (E.grows _))))
  have fail := marker (high.trans a) (high.trans low) (scalar_limit big) lp ltop it
    (n.trans (low.trans (P.grows _))) (l.trans (a.trans (P.grows _))) (len.trans a)
    (dr.trans (Nat.cast_le.mpr a)) h.pole_ne h.pole_ne_one cm (SecondChart.small_gT h hx hy hz)
    hg dg core.tests core.expand ((side_limit big).trans room)
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn cov fail).trans_eq (by ring))
  rintro i ⟨cert,hit,no⟩
  rcases lt_or_ge (Signed.atCore T g i) (initial u) with lo|hi
  · exact .inl ⟨cert,lo⟩
  have colors := SecondChart.seen_three.mp hit
  have active : tricolor (T.colors i (gT h 0)) (T.colors i (gT h 1))
      (T.colors i (gT h RatFunc.X)) :=
    (by decide +kernel : ∀ a b c : Fin 4, ({a,b,c} : Finset (Fin 4)) = {1,2,3} →
      tricolor a b c) _ _ _ colors
  refine .inr ⟨active,fun r => no ?_,hi⟩
  obtain ⟨s,ne,mem,col⟩ := r
  exact ⟨s,ne,opSet_mono _ ((marker_depth big up).trans inc) mem,col⟩

#print axioms marker
#print axioms nonhorizontal
end ConcreteF.ChildSide
