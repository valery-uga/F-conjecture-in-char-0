import SupportedCopies
import SupportedOnly
import ConfineEnergyLine

/-!
# The four points on a proposed supporting line

A confined tricolored triangle on a retained placement already provides
the input to the two-ray calculation at each vertex. On the resulting
list both endpoint colors occur twice on the same line. Every other
occurrence of the third color is off that line by the finite height
rule. No part of the argument uses a global coloring.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.BranchGeometry
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1250000
set_option maxRecDepth 4900
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

namespace Support

variable {T : Table Ground} {x y z : Pt Ground} {D n : ℕ} {χ : RatFunc Ground → Fin 4}

structure Extra (D : ℕ) (x y z : Pt Ground) (χ : RatFunc Ground → Fin 4)
    (s : Pt Ground × Pt Ground × Pt Ground) : Prop where
  mx : s.1 ∈ points D
  my : s.2.1 ∈ points D
  mz : s.2.2 ∈ points D
  nx : sec s.1 ≠ sec x
  ny : sec s.2.1 ≠ sec y
  nz : sec s.2.2 ≠ sec z
  cx : χ (sec s.1) = χ (sec x)
  cy : χ (sec s.2.1) = χ (sec y)
  cz : χ (sec s.2.2) = χ (sec z)
  off : ¬runs (sec y) (sec z-sec y) (sec s.1)
  left : runs (sec y) (sec z-sec y) (sec s.2.1)
  right : runs (sec y) (sec z-sec y) (sec s.2.2)

def confined (n : ℕ) (y z : Pt Ground) (χ : RatFunc Ground → Fin 4) :=
  ∀ R ∈ opSet omegaK n, isSection R →
    (χ R = χ (sec y) ∨ χ R = χ (sec z)) → runs (sec y) (sec z-sec y) R

theorem has_rep (no : ¬uniqueAt D x χ) : ∃ a ∈ points D, sec a ≠ sec x ∧ χ (sec a) = χ (sec x) := by
  unfold uniqueAt at no
  push Not at no
  obtain ⟨a,ma,ne,c⟩ := no
  exact ⟨a,ma,Two.sec_injective.ne ne,c⟩

private theorem turn {k : Type*} {a b c : k} {f : k → Fin 4} (h : seen {a,b,c} f) :
    seen {b,c,a} f := by
  rw [show ({b,c,a} : Finset k) = {a,b,c} by ext; simp; tauto]
  exact h

theorem outside (core : Core T) {i : T.Active} (hi : 0 < T.wt i)
    (mx : sec x ∈ opSet omegaK actionDepth) (my : sec y ∈ opSet omegaK actionDepth)
    (mz : sec z ∈ opSet omegaK actionDepth)
    (tri : seen {sec y,sec z,sec x} (T.colors i)) :
    ¬runs (sec y) (sec z-sec y) (sec x) :=
  MoveVertex.not_line T core.tests (small.one omegaK 0)
    (x:=y) (y:=z) (z:=x) my mz mx (seen_three.mp tri) i hi ⟨rfl,rfl,rfl⟩

theorem seed (core : Core T) {i : T.Active} (hi : 0 < T.wt i)
    (le : D+2 ≤ n) (cap : n ≤ actionDepth) (hy : y ∈ points D) (hz : z ∈ points D)
    (tri : seen {sec x,sec y,sec z} (T.colors i))
    (line : confined n y z (T.colors i))
    (no : ¬(uniqueAt D x (T.colors i) ∨ uniqueAt D y (T.colors i) ∨ uniqueAt D z (T.colors i))) :
    ∃ s, Extra D x y z (T.colors i) s := by
  obtain ⟨x',ax,nx,cx⟩ := has_rep (fun h => no (.inl h))
  obtain ⟨y',ay,ny,cy⟩ := has_rep (fun h => no (.inr (.inl h)))
  obtain ⟨z',az,nz,cz⟩ := has_rep (fun h => no (.inr (.inr h)))
  have short (r) (hr : r ∈ points D) : sec r ∈ opSet omegaK n :=
    opSet_mono _ le ((mem_points _).mp hr).sec_mem
  have a (r) (hr : r ∈ points D) : sec r ∈ opSet omegaK actionDepth :=
    opSet_mono _ cap (short r hr)
  have q : seen {sec y,sec z,sec x'} (T.colors i) := by
    rw [seen_three,cx]
    exact seen_three.mp (turn tri)
  exact ⟨(x',y',z'),ax,ay,az,nx,ny,nz,cx,cy,cz,
    outside core hi (a _ ax) (a _ hy) (a _ hz) q,
    line _ (short _ ay) ⟨_,_,rfl⟩ (.inl cy), line _ (short _ az) ⟨_,_,rfl⟩ (.inr cz)⟩

end Support

namespace Second
variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)

def seedDepth := b.scales.d+5
def copyDepth := jump 28 b.seedDepth

theorem seed_large : primeP ≤ b.seedDepth := b.scales.big.trans (Nat.le_add_right _ _)

theorem seed_price : b.seedDepth ≤ jump 10002 b.clock := by
  have t := b.large.trans (middle_ge _)
  have h : P (middle b.clock) ≤ jump 10001 b.clock :=
    (P_le_jump 10000 _).trans (jump_twice 10000 _)
  have m := (Nat.add_le_add h (by decide : 5 ≤ 9))
  exact m.trans (RayStage.prep b.large (by decide : 10001 < 10002))

theorem copy_price : b.copyDepth ≤ jump 10003 b.clock :=
  ((jump 28).mono b.seed_price).trans (jump_comp (by decide) (by decide))

theorem copy_limit : b.copyDepth+2 ≤ b.boardDepth := by
  have le := (Nat.add_le_add b.copy_price (by decide : 2 ≤ 9)).trans
    (RayStage.prep b.large (by decide : 10003 < 70000))
  unfold boardDepth depthOf
  exact le.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

def enriched (p : b.scales.Draw) (t : TripleIndex) (i : T.Active) :=
  let L := vertices b.scales p
  ∃ s, Support.Extra b.copyDepth (L t.val.1) (L t.val.2.1) (L t.val.2.2) (T.colors i) s

theorem twice_each (core : Core T) (p : b.scales.Draw) (t : TripleIndex) :
    mass T.wt (fun i => b.fromSide p t i ∧ ¬b.enriched p t i) ≤ 18*(b.seedDepth:ℝ)⁻¹ := by
  have bound : b.boardDepth ≤ actionDepth := b.lateReady.room
  have short := b.scales.global_short p
  have mx := short t.val.1
  have my := short t.val.2.1
  have mz := short t.val.2.2
  have use := Support.copies core b.seed_large (le_refl b.copyDepth)
    ((Nat.le_add_right _ 2).trans (b.copy_limit.trans bound)) mx my mz (b.scales.good p t)
  have grow : b.seedDepth ≤ b.copyDepth := (jump 28).grows _
  refine le_trans (Pencil.mass_pos T.wt_nn ?_) use
  rintro i hi ⟨q,no⟩
  refine ⟨q.1,Classical.byContradiction fun h => no ?_⟩
  exact Support.seed core hi b.copy_limit bound
    ((mem_points _).mpr (my.mono grow)) ((mem_points _).mpr (mz.mono grow)) q.1 q.2 h

theorem copies_cost : 18*(b.seedDepth:ℝ)⁻¹ ≤ localLoss/2 := by
  have h : (2:ℝ)^50 ≤ b.seedDepth := by
    exact_mod_cast ((by decide +kernel : 2^50 ≤ 2^816).trans (primeP_large.le.trans b.seed_large))
  exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h)
    (by norm_num : (0:ℝ) ≤ 18)).trans (by norm_num [localLoss])

end Second
#print axioms Support.seed
#print axioms Second.copy_limit
#print axioms Second.twice_each
#print axioms Second.copies_cost
end ConcreteF.Windows
