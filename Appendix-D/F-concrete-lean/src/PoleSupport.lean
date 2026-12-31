import PoleFit

/-!
# The confined child on the actual Hesse placements

The mass of enriched side failures with the correct fourth color is
at most 2^(-44). This bound already includes the possible namings,
the choices of extra representatives and both Hesse ray partners.
-/
open scoped Classical
open RationalSections.Rooted
open ConcreteF.Final ConcreteF.Physical ConcreteF.SecondChart
open ConcreteF.BranchGeometry ConcreteF.ManyPole
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1700000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)
variable (p : b.scales.Draw) (t : TripleIndex)

def childMiss (D : ℕ) (i : T.Active) :=
  b.placeOdd p i ∧ b.fromSide p t i ∧ b.enriched p t i ∧ ordered b.scales T p t i ∧
    ¬Weak (plane D) (b.childColors p t i)

def childNamed (D : ℕ) (s : Two.Index b.copyDepth × Hesse × Hesse) :=
  Ray.fixed T (vertices b.scales p) t (b.scales.good p t) b.copyDepth b.boardDepth D s.1.1
    (s.1.2.1.val,s.1.2.2.1.val,s.1.2.2.2.val) s.2.1 s.2.2

theorem coveredChild (core : Core T) {i : T.Active} (pos : 0 < T.wt i) {D : ℕ}
    (fail : b.childMiss p t D i) : ∃ s, b.childNamed p t D s i := by
  obtain ⟨odd,⟨tri,side⟩,⟨s,extra⟩,ord,bad⟩ := fail
  obtain ⟨j,l,pair⟩ := partners b.scales core pos odd tri side
  let L := vertices b.scales p
  obtain ⟨f,hf⟩ := Support.choose_color (x:=L t.val.1) (y:=L t.val.2.1)
    (z:=L t.val.2.2) (χ:=T.colors i) tri
  let k : Two.Index b.copyDepth := (f,⟨s.1,extra.mx⟩,⟨s.2.1,extra.my⟩,⟨s.2.2,extra.mz⟩)
  exact ⟨(k,j,l),⟨extra,hf,side,ord,bad⟩,pair⟩

theorem confined_child (core : Core T) {D : ℕ} (child : b.boardDepth ≤ D) :
    mass T.wt (b.childMiss p t D) ≤ localLoss/8 := by
  have base : late b.clock ≤ b.boardDepth :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have fit := Ray.fit b.highCopy b.copy_price base child b.lateReady.room
  have mem (i) : Bdd omegaK b.copyDepth (vertices b.scales p i) :=
    (b.scales.global_short p i).mono ((jump 28).grows b.seedDepth)
  have price (s) : mass T.wt (b.childNamed p t D s) ≤ 2*(Ray.samples b.clock:ℝ)⁻¹ :=
    Ray.named core fit (V := vertices b.scales p) (t := t) (b.scales.good p t) mem _ _ _ _
  refine (Pencil.mass_pos T.wt_nn (E:=b.childMiss p t D) (fun _ hi h => b.coveredChild p t core hi h)).trans
    ((mass_exists_le _ T.wt_nn (b.childNamed p t D)).trans ?_)
  refine (Finset.sum_le_sum (fun s _ => price s)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact Ray.charge b.highCopy b.copy_price

#print axioms confined_child
end ConcreteF.Windows.Second
