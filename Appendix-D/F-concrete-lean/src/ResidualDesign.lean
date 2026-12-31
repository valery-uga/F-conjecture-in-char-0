import ResidualMotion
import ResidualMeasure

/-!
# Compiling one geometric list of requests to the arithmetic experiment

A design specifies the initial box, the finite targets, the returned
scalars and the sets of places that they reserve. Its tests concern
only radii, centers, norms, and membership in finite lists. GridChecks
supply the common lattice at the end of the construction. In particular
the design is independent of the lattice and of the exponent box used
to realize the final laws.
-/
open MeasureTheory Set
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual.Reservation
open Cyclic Scale
variable {A P I B k : Type} {K : P → Type} [∀ v, NormedField (K v)]
    [Field k] [Fintype A] [Fintype P] [Fintype B]

structure Design (χ : k →+* Space A K) (S : I → Finset kˣ)
    (pairs : Finset (k × k)) (B : Type) [Fintype B] (t : ℝ) where
  pool : Pool A K (fun i => ↥(S i)) B
  principal : ∀ i (a : ↥(S i)), pool.genVal i a = (χ a.val.val).2
  old : Block A K
  active : Set P
  reserve : ∀ i, pool.sites i ⊆ active
  oldOff : ∀ v, v ∉ active → old.RingAt v
  outside : ∀ b v, v ∉ active → (pool.base b).RingAt v
  coeff : ∀ b ∈ pairs, Integral activeᶜ (χ b.1) ∧ Integral activeᶜ (χ b.2)
  coeffSites : ∀ b ∈ pairs, ∀ i,
    Integral (pool.sites i) (χ b.1) ∧ Integral (pool.sites i) (χ b.2)
  wide : 1 ≤ ((pool.N:ℝ)+2)*t
  δ : ℝ
  pos : 0 < δ
  small : δ < 1/10
  cost : 12*Fintype.card A*δ ≤ t
  arch : ∀ i (a : ↥(S i)) v,
    ‖(χ a.val.val).1 v-1‖ * (‖old.c v‖+old.R v) ≤ δ*old.R v
  unit : ∀ i (a : ↥(S i)) v, v ∉ pool.sites i → ‖(χ a.val.val).2 v‖ = 1
  fin : ∀ i (a : ↥(S i)) v, v ∉ pool.sites i →
    ‖(χ a.val.val).2 v - 1‖ * ‖old.d v‖ ≤ old.S v
  mesh : BoxMesh A K
  rate : (26*Fintype.card A + 2*(Finset.univ.filter (fun v => v ∈ active)).card)*mesh.a ≤ 2*t
  fitOld : old.Fits mesh
  fit : ∀ b ∈ pairs, ∀ x ∈ pool.domain, ∀ y ∈ pool.domain, ∀ i n l,
    ((pool.frame i n l).moved (linear χ b x y)).Fits mesh

variable {χ : k →+* Space A K} {S : I → Finset kˣ} {pairs : Finset (k × k)}
    {t : ℝ} {J H : Type} [CommMonoid H] [Fintype J]
    [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)]
    (D : Design χ S pairs B t)

/-- The lattice hypotheses are independent of the box refinement
proof. The two small error bounds range only over ordinary exponents. -/
structure GridChecks (D : Design χ S pairs B t) (z : k) (e : ℕ)
    (R : Scale H (Space A K) k) (G : J → H) (n : ℕ) where
  Λ : Subring k
  j : H → k →+ Space A K
  cells : ∀ h, Cells Λ.toAddSubgroup (j h) (R.round h)
  compact : ∀ h, ∀ E, IsCompact E → (R.round h '' E).Finite
  integral : ∀ b ∈ pairs, b.1 ∈ Λ ∧ b.2 ∈ Λ
  comm : ∀ h a b, j h (a*b) = χ a*j h b
  net : D.mesh.Net
  mesh : ∀ s : D.mesh.Index net, ∃ l, ∀ x, R.mul (G l) x = D.mesh.paddedMultiplier net D.active s * x
  mask : ∀ i a, ∃ l, ∀ x, R.mul (G l) x = gen A (D.pool.sites i) (D.pool.genVal i) a * x
  short : ∀ g : Grid J n, ∀ x ∈ D.pool.domain, RatFunc.C (R.round (point G g) x) ∈ opSet z e
  error : ℝ
  ac : ∀ g : Grid J n, ∀ x v,
    ‖x.1 v - (j (point G g) (R.round (point G g) x)).1 v‖ ≤ error
  fc : ∀ g : Grid J n, ∀ x v,
    ‖x.2 v - (j (point G g) (R.round (point G g) x)).2 v‖ ≤ error
  site : A
  atom : ∀ b, error ≤ t*(D.pool.base b).R site
  arch : ∀ b ∈ pairs, ∀ l v, (‖(χ b.1).1 v‖ + ‖(χ b.2).1 v‖)*error ≤ D.δ*(D.pool.base l).R v
  fin : ∀ b ∈ pairs, ∀ l v,
    max (‖(χ b.1).2 v‖*error) (‖(χ b.2).2 v‖*error) ≤ (D.pool.base l).S v
  principal : ∀ i (a : ↥(S i)), ∀ g : Grid J n,
    Principal t D.old.law (R.round (point G g)) a.val.val (fun x => χ a.val.val*x)

end ConcreteF.TriEnergy.Residual.Reservation
