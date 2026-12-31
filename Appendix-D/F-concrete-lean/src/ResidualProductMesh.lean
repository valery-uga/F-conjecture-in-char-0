import ResidualProductStability
import ResidualDiscRefine
import ResidualBallMesh

/-!
# A simultaneous finite list of nonzero local multipliers

The grid depends on the size bounds and the precision. Its index type,
reference measure, and multiplier map are independent of the particular
centers and radii being approximated.
-/
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace ConcreteF.TriEnergy.Residual

structure BoxMesh (A : Type) {P : Type} (K : P → Type) [∀ i, NormedField (K i)] where
  a : ℝ
  N : ℕ
  e : A → ℝ
  b : A → ℝ
  B : A → ℝ
  U : A → ℝ
  m : A → ℝ
  E : P → ℝ
  V : P → ℝ
  u : ∀ i, K i
  g : ∀ i, K i
  ha : 0 < a
  ha' : a < 1/10
  he : ∀ i, 0 < e i
  he' : ∀ i, e i ≤ a*m i/(B i+m i)
  hm : ∀ i, 0 < m i
  hb : ∀ i, 0 < b i
  hb' : ∀ i, b i ≤ a*m i
  hE : ∀ i, 0 < E i
  hE' : ∀ i, E i < 1
  hu : ∀ i, u i ≠ 0
  hg : ∀ i, g i ≠ 0
  cont : ∀ i, ‖g i‖ < 1
  count : 1 ≤ (N:ℝ)*a

namespace BoxMesh

variable {A P : Type} {K : P → Type} [∀ i, NormedField (K i)] (M : BoxMesh A K)

def threshold (i : P) := ‖M.u i‖*‖M.g i‖^M.N

theorem threshold_pos (i : P) : 0 < M.threshold i :=
  mul_pos (norm_pos_iff.mpr (M.hu i)) (pow_pos (norm_pos_iff.mpr (M.hg i)) _)

def Net := {T : ∀ i, Finset (K i) // ∀ i, Covers (T i) (M.V i) (M.E i*M.threshold i)}

theorem net_exists [∀ i, ProperSpace (K i)] : Nonempty M.Net := by
  choose T hT using fun i => ball_cover (K := K i) (M.V i) (mul_pos (M.hE i) (M.threshold_pos i))
  exact ⟨⟨T,hT⟩⟩

def compactNet [∀ i, ProperSpace (K i)] : M.Net := M.net_exists.some

variable (T : M.Net)

abbrev Index :=
  (∀ i, discReps M.a (M.e i) (M.b i) (M.U i)) ×
  (∀ i, ↥(ballGrid (T.val i) (M.V i) (M.threshold i)))

def multiplier (s : M.Index T) : (A → ℂ) × (∀ i, K i) :=
  ((fun i => (s.1 i).val), fun i => (s.2 i).val)

theorem nonzero (s : M.Index T) :
    (∀ i, (M.multiplier T s).1 i ≠ 0) ∧ (∀ i, (M.multiplier T s).2 i ≠ 0) :=
  ⟨fun i => discReps_nonzero (s.1 i),fun i => ballGrid_nonzero (M.threshold_pos i) (s.2 i)⟩

structure Admits (c : A → ℂ) (R : A → ℝ) (d : ∀ i, K i) (S : P → ℝ) : Prop where
  center : ∀ i, ‖c i‖ ≤ M.B i
  radius : ∀ i, M.m i ≤ R i
  size : ∀ i, ‖c i‖+R i ≤ M.U i
  motion : ∀ i, M.E i * ‖d i‖ ≤ S i
  bound : ∀ i, ‖d i‖+S i ≤ M.V i
  small : ∀ i, ‖M.u i‖ ≤ S i

variable [Fintype A] [Fintype P] [∀ i, ProperSpace (K i)] [∀ i, MeasurableSpace (K i)]
    [∀ i, BorelSpace (K i)] [∀ i, IsUltrametricDist (K i)]

abbrev reference := boxLaw (K := K) (fun _ => 1) M.e (fun _ => 1) M.E M.hE

omit [∀ i, IsUltrametricDist (K i)] in
theorem reference_probability : IsProbabilityMeasure M.reference :=
  boxLaw_probability _ _ _ _ _ M.he

variable {c : A → ℂ} {R : A → ℝ} {d : ∀ i, K i} {S : P → ℝ} {ε : ℝ}

theorem split {J : Type} {D : J → (A → ℂ) × (∀ i, K i) → (A → ℂ) × (∀ i, K i)}
    (hS : ∀ i, 0 < S i) (h : M.Admits c R d S)
    (le : (26*Fintype.card A + 2*Fintype.card P)*M.a ≤ ε)
    (incl : ∀ s : M.Index T, ∃ j, ∀ x, D j x = M.multiplier T s * x) :
    Split ε D (boxLaw c R d S hS) M.reference := by
  refine boxLaw_split c R d S hS (fun i => (M.hm i).trans_le (h.radius i))
    M.e M.E M.he M.hE (fun i => projectDisc M.a (M.e i) (M.b i) (M.U i))
    (fun _ => Subtype.val) (fun i => projectBall (T.val i) (M.V i) (M.threshold i) (M.E i))
    (fun _ => Subtype.val) ?_ ?_ le (fun u v => incl (u,v))
  · exact fun i => discLaw_refinement M.ha M.ha' (h.center i) (M.hm i)
      (h.radius i) (h.size i) (M.he i) (M.he' i) (M.hb i) (M.hb' i)
  exact fun i => ballLaw_refinement (hS i) (M.hE i) (M.hE' i) (h.motion i)
    (h.bound i) (M.hu i) (h.small i) (M.hg i) (M.cont i) M.count (T.property i)

theorem boxLaw_mesh (hS : ∀ i, 0 < S i) (h : M.Admits c R d S)
    (le : (26*Fintype.card A + 2*Fintype.card P)*M.a ≤ ε) :
    Split ε (fun s x => M.multiplier T s * x) (boxLaw c R d S hS) M.reference :=
  M.split T hS h le (fun s => ⟨s,fun _ => rfl⟩)

#print axioms net_exists
#print axioms nonzero
#print axioms boxLaw_mesh
end BoxMesh
end ConcreteF.TriEnergy.Residual
