import PencilPrice

/-!
# A joint witness prepared for every later frame request

The continuation K first charges an entire H₂ chart after the common
window has been selected. The upfront price for the resulting pencil
is H₆(K). The later chart can see the same witness on the full union
of regular certificates, with no extra loss from choosing one of them.
-/
open scoped Classical
open ExplicitCurve
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Windows
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.SecondChart (Bdd Pick)
noncomputable section
namespace ConcreteF.Pencil

set_option maxHeartbeats 1350000
set_option maxRecDepth 4300
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {u x A c d n e : ℕ} {α η : ℝ} {K : Size}

structure Paid (u A : ℕ) (α η : ℝ) : Prop where
  range : Range u A (price u α) η
  first : firstSteps (price u α) η ≤ A
  next : nextSteps (price u α) η ≤ A
  many : total u * 27 ≤ count A

theorem restrict_depth {x y z : Pt Ground} (r : Ready T x y z c n α η)
    (le : e ≤ n) : Ready T x y z c e α η := by
  obtain ⟨f,m,h⟩ := r
  exact ⟨f,m,fun i => ⟨(h i).1, (h i).2.weaken (Finset.Subset.refl _) le_rfl le le_rfl⟩⟩

theorem same_time (K : Size) (q : Paid u A α η)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 6 K A ≤ d) :
    ∃ c, A ≤ c ∧ H 2 K (E c) ≤ H 6 K A ∧
      ∀ j : Code u, ∃ w : T.Point → ℝ, UnitVector T w ∧
        Joint T w (sites c) (pencilWidth u c (price u α) η) (u+4) (H 2 K (E c)) η ∧
        mass T.wt (fun i => present T (realize u j) i ∧
          w (row T T.core i) < outcome (price u α)) ≤ price u α := by
  have h := q.range
  have le := h.input
  have many : Fintype.card (Code u × Pick) ≤ count A := by
    rw [Fintype.card_prod,SecondChart.pick_count]
    exact q.many
  have bound := (priced K h.big h.input).trans lim
  obtain ⟨c,ac,kc,w⟩ := common (fun i : Code u × Pick => X (realize u i.1) i.2)
    (fun i => Y (realize u i.1) i.2) (fun i => Z (realize u i.1) i.2)
    (H 4 K) h.big h.degree h.coeff h.flat (by omega)
    (fun i => realize_small u _ _) (fun i => realize_small u _ _) (fun i => realize_small u _ _)
    many (portion_pos h.ha) (portion_le h.ha1) (initial_pos h.valid)
    h.tol test expanded bound
  have has := spend K (h.big.trans ac) (q.first.trans ac) (q.next.trans ac)
  have dep : u+4+5 ≤ H 2 K (E c) := le.trans (ac.trans ((E.grows c).trans ((H 2 K).grows _)))
  have dx : H 4 (H 4 K) A ≤ H 6 K A := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ 30).trans (priced K h.big h.input))
  refine ⟨c,ac,(cost_ge _ _ _).trans (has.trans (kc.trans dx)),fun j => ?_⟩
  exact one_certificate h (realize_small u j) ac dep (by omega) test
    (fun i => restrict_depth (w (j,i)) has)

theorem prepared (K : Size) (q : Paid u A α η)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 6 K A ≤ d) :
    ∃ c, A ≤ c ∧ H 2 K (E c) ≤ H 6 K A ∧
    ∃ w : T.Point → ℝ, UnitVector T w ∧
      Joint T w (sites c) (pencilWidth u c (price u α) η) (u+4) (H 2 K (E c)) η ∧
      mass T.wt (fun j => Cert (plane u) (T.colors j) ∧
        w (row T T.core j) < threshold u α) ≤ α := by
  obtain ⟨c,ac,kc,good⟩ := same_time K q test expanded lim
  choose g unit joint loss using good
  refine ⟨c,ac,kc,mix T (weight u) g,mixed_unit unit,?_,mixed_coverage unit loss⟩
  exact fun z hz => ⟨fun a ha => mixed_drift unit _ (fun i => (joint i z hz).1 a ha),
    fun a ha => mixed_drift unit _ (fun i => (joint i z hz).2 a ha)⟩

namespace Chart
open ConcreteF.TriEnergy.Signed (moveConst Moves)

theorem narrow {z : ℕ} {a : RegularFrame T K z α} :
    z ≤ cutDenom a.x :=
  ((frame_le _).trans ((E.grows _).trans a.large)).trans
    ((Nat.le_self_pow (by decide : 6 ≠ 0) a.x).trans
     ((Nat.le_mul_of_pos_left _ (by decide : 0 < 480)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))))

theorem transfer {η' γ : ℝ} {g : T.Point → ℝ}
    (q : Paid u A α η) (ac : A ≤ c)
    (joint : Joint T g (sites c) (pencilWidth u c (price u α) η) (u+4) (H 2 K (E c)) η)
    (a : RegularFrame T K (E c) γ) (le : η ≤ η') :
    Moves T g (additiveTests a) η' := by
  have lo := q.range.big.trans ac
  have room := lo.trans (E.grows _)
  have d1 := end_le_chart a (le_refl _) room
  have d2 : E c ≤ a.x := (frame_le _).trans ((E.grows _).trans a.large)
  have wid := width_paid q.range.degree (q.range.input.trans ac)
    (q.first.trans ac) (q.next.trans ac)
  have c0 := TriEnergy.Pencil.axes joint
  intro m hm
  obtain ⟨s,ms,small,rfl⟩ := (placeShifts_mem _ _).mp hm
  apply le_trans _ le
  apply c0.1
  refine Signed.mem_addWin.mpr ⟨opSet_mono _ d1 ms,?_⟩
  intro v hv
  have p : 0 < (E c:ℝ) := Nat.cast_pos.mpr (primeP_prime.pos.trans_le room)
  exact (small v (sites_mono ((E.grows _).trans d2) hv)).trans
    ((inv_anti₀ p (Nat.cast_le.mpr (narrow (a := a)))).trans wid)

end Chart
#print axioms same_time
#print axioms prepared
#print axioms Chart.transfer
end ConcreteF.Pencil
