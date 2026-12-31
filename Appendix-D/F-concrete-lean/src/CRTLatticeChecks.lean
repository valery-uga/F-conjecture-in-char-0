import CRTLatticeGrid
import CRTLatticePadCost
import ResidualDesign
import ResidualPrice

/-!
# From a bounded design to all the lattice checks in the energy experiment

The analytic comparison of two different cells is derived for the
specific law of the old box. It is not an input to the constructor.
The hypotheses only specify finite memberships, norm bounds and the
lower bounds on radii and tolerances.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve MeasureTheory
open ConcreteF.TriEnergy.Residual
open ConcreteF.TriEnergy.Residual.Cyclic
open ConcreteF.TriEnergy.Residual.Reservation (Design GridChecks gen)
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 4500
set_option maxHeartbeats 2200000
attribute [local irreducible] ConcreteF.dimD

variable {P : Finset Place} {I X J : Type} [Fintype X] [Fintype J]
    {S : I → Finset Groundˣ} {pairs : Finset (Ground × Ground)} {t : ℝ}
    {B N e : ℕ} {G : J → Idele P}

/-- A design over this particular coefficient field. -/
abbrev GroundDesign (P : Finset Place) (S : I → Finset Groundˣ)
    (pairs : Finset (Ground × Ground)) (X : Type) [Fintype X] (t : ℝ) :=
  Design (A := InfinitePlace Ground) (K := fun v : ↥P => Local v.val)
    (diagRing P) S pairs X t

variable (D : GroundDesign P S pairs X t)

structure DesignCaps (D : GroundDesign P S pairs X t) (B : ℕ) : Prop where
  big : primeP ≤ B
  tol : (B:ℝ)⁻¹ ≤ t
  δ : (B:ℝ)⁻¹ ≤ D.δ
  oldA : ∀ i, (B:ℝ)⁻¹ ≤ D.old.R i
  oldF : ∀ i, (B:ℝ)⁻¹ ≤ D.old.S i
  ballA : ∀ l i, (B:ℝ)⁻¹ ≤ (D.pool.base l).R i
  ballF : ∀ l i, (B:ℝ)⁻¹ ≤ (D.pool.base l).S i
  domain : ∀ x ∈ D.pool.domain, Capped x B
  integral : ∀ b ∈ pairs, IntegralAway P b.1 ∧ IntegralAway P b.2
  coeff : ∀ b ∈ pairs, Capped (diagRing P b.1) B ∧ Capped (diagRing P b.2) B
  support : ∀ i (a : ↥(S i)), Supported P a.val.val
  inverse : ∀ i (a : ↥(S i)), Capped ((principal P a.val.ne_zero)⁻¹).val B

theorem arch_count_le (big : primeP ≤ B) :
    (Fintype.card (InfinitePlace Ground):ℝ) ≤ B := by
  have d := count_complex
  unfold dimD at d
  exact Nat.cast_le.mpr (by omega)

theorem grid_principal (C : GridControl B G N) (caps : DesignCaps D B)
    (i : I) (a : ↥(S i)) (g : Grid J N) :
    Scale.Principal t D.old.law (r C.hm C.hn (point G g)) a.val.val
      (fun x => diagRing P a.val.val * x) := by
  let h := point G g
  have big := budget_real caps.big
  have δ := Price.small big
  obtain ⟨μ,rep⟩ := (D.old.finite (r_compact C.hm C.hn h)).realize
    (r_cells C.hm C.hn C.suit h).fibers
  exact box_principal D.old.c D.old.R D.old.d D.old.S D.old.hS D.old.hR C.hm C.hn C.suit
    h a.val.ne_zero (caps.support i a) rep δ.1 δ.2
    (Price.cost big (arch_count_le caps.big) caps.tol)
    (fun v => (C.errArch g v).trans (Price.hit big (caps.oldA v)))
    (fun v => (C.auxArch g _ (caps.inverse i a) v).trans (Price.hit big (caps.oldA v)))
    (fun v => (C.errFin g v).trans (Price.single big (caps.oldF v)))
    (fun v => (C.auxFin g _ (caps.inverse i a) v).trans (Price.single big (caps.oldF v)))

def compileGrid (C : GridControl B G N) (caps : DesignCaps D B)
    (T : D.mesh.Net)
    (mesh : ∀ s : D.mesh.Index T, ∃ l, G l = paddedIdele D.mesh T D.active s)
    (mask : ∀ i a, ∃ l, (G l).val =
      gen (InfinitePlace Ground) (D.pool.sites i) (D.pool.genVal i) a)
    (depth : E (E (E B)) ≤ e) :
    GridChecks D omegaK e (scale P C.hm C.hn C.suit) G N := by
  have big := budget_real caps.big
  let site := InfinitePlace.mk (IsAlgClosed.lift : Ground →ₐ[ℚ] ℂ).toRingHom
  refine {
    Λ := integers P
    j := fun h => j C.n h
    cells := fun h => r_cells C.hm C.hn C.suit h
    compact := fun h => r_compact C.hm C.hn h
    integral := caps.integral
    comm := fun h a b => (stretch_j C.n h a b).symm
    net := T
    mesh := ?_
    mask := ?_
    short := fun g x hx => opSet_mono _ depth (C.short g x (caps.domain x hx))
    error := ((B:ℝ)^5)⁻¹
    ac := fun g x v => (r_arch C.hm C.hn (point G g) x v).trans (C.errArch g v)
    fc := fun g x v => (r_fin C.hm C.hn (point G g) x v).trans (C.errFin g v)
    site := site
    atom := fun l => Price.atom big (caps.ballA l site) caps.tol
    arch := fun b hb l v => Price.motion big (caps.ballA l v) caps.δ
      ((caps.coeff b hb).1.1 v) ((caps.coeff b hb).2.1 v)
    fin := fun b hb l v => Price.finite big (caps.ballF l v)
      ((caps.coeff b hb).1.2 v) ((caps.coeff b hb).2.2 v)
    principal := grid_principal D C caps
  }
  · intro s
    obtain ⟨l,eq⟩ := mesh s
    exact ⟨l,fun x => by rw [eq]; rfl⟩
  intro i a
  obtain ⟨l,eq⟩ := mask i a
  exact ⟨l,fun x => congrArg (· * x) eq⟩

#print axioms grid_principal
#print axioms compileGrid
end ConcreteF.CRT.Lattice
