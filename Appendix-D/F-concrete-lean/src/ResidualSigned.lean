import ResidualSignedTree

/-!
# Simultaneous signed side witnesses on a horizontal triangle

The chosen two witnesses cover the entire tricolor event up to the
specified loss. At the same window they have signed decompositions
for every eligible family of cut tests. Both the common and independent
level experiments have been discharged inside the arithmetic tree.
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 5500
set_option maxHeartbeats 1500000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {t α : ℝ} {K : Size} {x d e u A : ℕ} {o : Branch t} {ht : 0 < t}
    {T : Table Ground}

/-- The selected window is fixed before the family Y is given.
The same two functions f are used for every family. -/
def Decomposable (T : Table Ground) (x u : ℕ) (t : ℝ) (f : Fin 2 → T.Point → ℝ) :=
  ∀ Y : Cut ↥(sites x) → Finset Groundˣ, Eligible (sites x) u (precision x) Y →
    ∃ c : Fin 2 → ↥(sites x) → T.Point → ℝ, ∀ i,
      PairOutput T (f i) (c i) t ∧
      PairMotion T (c i) t (fun C => (Y C).image (pairAction Ground i)) ∧
      ∀ v p, |c i v p| ≤ 1

theorem PreparedNode.pieces (h : PreparedNode x u e o ht)
    (test : T.tests omegaK d) (bd : T.Boundary omegaK d)
    (ex : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card)
    (hd : 0 < d) (sm : 1/(d:ℝ) ≤ t) (lim : e+3 ≤ d)
    (small : t ≤ 1/1024) (a : PairMinima T o t) :
    Decomposable T x u t a.b := by
  intro Y hy
  obtain ⟨φ,need,inc,done⟩ := h.respond hy
  let v := Classical.choice (sites_nonempty x)
  obtain ⟨j,_,both⟩ := (horizontalPlan x u ht).paired_output
    (liftedGen φ (basisGen (sites x) u)) (signGen h.place.two)
    (radiusGen h.place.two h.place.cap) v test bd ex hd sm lim ht small a (done T)
    Y φ inc need
  exact ⟨_,both⟩

structure SideFrame (T : Table Ground) (K : Size) (A e : ℕ) (α t : ℝ) where
  x : ℕ
  b : ℕ
  large : A ≤ x
  window : E x ≤ b
  price : b ≤ e
  f : Fin 2 → T.Point → ℝ
  cover : mass T.wt (fun s => baseEvent T s ∧
    ∀ i, f i (row T T.core s) < (α^3/2^16)/4) < α
  finite : ∀ i, FiniteVec T (f i)
  nonneg : ∀ i, 0 ≤ f i
  unit : ∀ i p, f i p ≤ 1
  norm : ∀ i, rootNorm T (f i) ≤ 1
  support : ∀ i (p : T.Point), p.1 ∉ T.expand omegaK (e+7) → f i p = 0
  drift : ∀ i, ∀ a ∈ extra x (K b),
    rootNorm T (shift T (pairAction Ground i a) (f i) - f i) ≤ 4*t
  divide : Decomposable T x (K b) t f

theorem expand_twice (hd : 0 < d)
    (ex : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card) :
    (T.expand omegaK d).card ≤ 2*T.core.card := by
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [← Nat.mul_assoc]
  exact ex.trans (Nat.mul_le_mul_right _ (show d+1 ≤ d*2 by omega))

theorem signed_horizontal (K : Size) (big : primeP ≤ A)
    (ha : 0 < α) (ha1 : α ≤ 1) (ht : 0 < t)
    (small : t ≤ (α^3/2^16)/1024) (tol : t⁻¹ ≤ A)
    (test : T.tests omegaK d) (bd : T.Boundary omegaK d)
    (ex : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card)
    (hd : 0 < d) (sm : 1/(d:ℝ) ≤ t) (lim : H 1 K A + 3 ≤ d) :
    Nonempty (SideFrame T K A (H 1 K A) α t) := by
  have small' := upper_t ha ha1 small
  obtain ⟨p,ok⟩ := signed_tree K big ht (small'.trans (by norm_num)) tol
  have rows : Correct (RowReady K {(1,0)} (H 1 K A)) A A (H 1 K A) p :=
    ⟨ok.tree,ok.result,ok.state,fun i => (ok.spec i).rows⟩
  obtain ⟨n,a,hit⟩ := rows.pair_minima test (expand_twice hd ex) ha ha1 ht small lim
  obtain ⟨b,u,wb,be,center,ask,ue,ready⟩ := (ok.spec n).node
  have out := horizontal_outputs test ht.le a
  refine ⟨⟨_,_,ok.state n,wb,be,a.b,hit,
    a.b_finite (fun _ => finiteVec_indicator T (baseEvent T)),fun i => (out i).1,
    fun i => (out i).2.1,fun i => (out i).2.2.1,?_,
    fun i g hg => (out i).2.2.2 g (ask hg),
    ready.pieces test bd ex hd sm ((Nat.add_le_add_right ue 3).trans lim) small' a⟩⟩
  intro i
  have le := be.trans (Nat.le_add_right _ 4)
  exact a.indicator_support i (pair_depth (H 1 K A) i).1 (pair_depth (H 1 K A) i).2
    (fun g hg => opSet_mono _ le (center.short ⟨g,hg⟩))

#print axioms PreparedNode.pieces
#print axioms signed_horizontal
end ConcreteF.TriEnergy.Residual.FixedField
