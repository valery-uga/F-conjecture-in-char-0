import ConfineEnergySelect
import ResidualSides

/-!
# A common arithmetic window for the two point dilations

Use the concrete scalar construction with coefficient pair (1,0).
Once the window has been selected, the drift test is the full
multiplier list at the continuation's depth.
-/
open scoped Classical NumberField
open RationalSections.LabelHeight RationalSections.Compactness ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice ConcreteF.Final
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Tree ConcreteF.TwoCenter
open ConcreteF.TriEnergy.Residual.FixedField
noncomputable section
namespace ConcreteF.Confine
set_option exponentiation.threshold 2048
set_option maxRecDepth 4900
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {α η t : ℝ} {A d e r : ℕ} {T : Table Ground} {x y z u l : RatFunc Ground}
    {K : Size} {W : T.Active → Prop} {p : Paint}

def Covered (T : Table Ground) (K : Size) (A e : ℕ) (W : T.Active → Prop)
    (y z : RatFunc Ground) (α η : ℝ) :=
  ∃ a b : ℕ, A ≤ a ∧ E a ≤ b ∧ b ≤ e ∧ ∃ f : Fin 2 → T.Point → ℝ,
    mass T.wt (fun s => W s ∧ ∀ i, f i (row T T.core s) < (α^3/2^15)/4) < α ∧
    ∀ i, FiniteVec T (f i) ∧ 0 ≤ f i ∧ (∀ v, f i v ≤ 1) ∧ rootNorm T (f i) ≤ 1 ∧
      (∀ v : T.Point, v.1 ∉ T.expand omegaK (e+2) → f i v = 0) ∧
      ∀ r ∈ extra a (K b), rootNorm T (shift T (dilation (centers y z i) r) (f i) - f i) ≤ η

theorem covered_at {g : Bundle t (levels t)}
    (work : Correct (RowReady K {(1,0)} e) A A r g)
    (ha : 0 < α) (ha1 : α ≤ 1) (ht : 0 < t) (small : t ≤ (α^3/2^15)/1024)
    (move : 4*t ≤ η) (test : T.tests omegaK d)
    (expanded : (T.expand omegaK d).card ≤ 2*T.core.card) (lim : e+4 ≤ d)
    (hl : l ≠ 0) (px : x ∈ sectionPlane u l) (py : y ∈ sectionPlane u l)
    (pz : z ∈ sectionPlane u l) (hx : x ∈ opSet omegaK e) (hy : y ∈ opSet omegaK e)
    (hz : z ∈ opSet omegaK e) (sub : ∀ i, W i → named T omegaK e p x y z i) :
    Covered T K A e W y z α η := by
  have arith (n) : RowInput T (g.offers n) omegaK e t :=
    (work.spec n).rows T pairWeight pairWeight_law.nn _ _ _ _
      (fun _ => Finset.mem_singleton_self _) (by simp)
  obtain ⟨n,a,hit⟩ := pick_both T test expanded hl px py pz hx hy hz lim ha ha1 ht small sub
    _ work.tree arith
  have size := size_bound T test hl px py pz hx hy hz ((Nat.le_add_right _ _).trans lim) sub
  have all := bounds T a size ht hy hz (work.spec n).front.center
  obtain ⟨b,wb,be,_,use⟩ := (work.spec n).front
  refine ⟨_,b,work.state n,wb,be,a.b,hit,fun i => ?_⟩
  obtain ⟨fin,pos,bd,norm,supp,dr⟩ := all i
  exact ⟨fin,pos,bd,norm,supp,fun v hv => (dr v (use hv)).trans move⟩

theorem subevent_sides (K : Size) (big : primeP ≤ A) (base : scalarBound primeP ≤ A)
    (ha : 0 < α) (ha1 : α ≤ 1) (he : 0 < η) (tol : (driftRate α η)⁻¹ ≤ A)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 1 K A+4 ≤ d)
    (hl : l ≠ 0) (px : x ∈ sectionPlane u l) (py : y ∈ sectionPlane u l)
    (pz : z ∈ sectionPlane u l) (hx : x ∈ opSet omegaK (H 1 K A))
    (hy : y ∈ opSet omegaK (H 1 K A)) (hz : z ∈ opSet omegaK (H 1 K A))
    (sub : ∀ i, W i → named T omegaK (H 1 K A) p x y z i) :
    Covered T K A (H 1 K A) W y z α η := by
  have pos := drift_pos ha he
  have rule := row_rule K (pairCoefficients base) big pos (drift_small ha ha1 η) tol le_rfl
  obtain ⟨g,hg⟩ := rule.tree
  have h1 : driftRate α η ≤ (α^3/2^15)/1024 :=
    (min_le_left _ _).trans (by linarith only [pow_pos ha 3])
  have h2 : 4*driftRate α η ≤ η := by
    have h : driftRate α η ≤ η/4 := min_le_right _ _
    linarith only [h]
  exact covered_at hg ha ha1 pos h1 h2 test expanded lim hl px py pz hx hy hz sub

theorem sides (K : Size) (big : primeP ≤ A) (base : scalarBound primeP ≤ A)
    (ha : 0 < α) (ha1 : α ≤ 1) (he : 0 < η) (tol : (driftRate α η)⁻¹ ≤ A)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 1 K A+4 ≤ d)
    (hl : l ≠ 0) (px : x ∈ sectionPlane u l) (py : y ∈ sectionPlane u l)
    (pz : z ∈ sectionPlane u l) (hx : x ∈ opSet omegaK (H 1 K A))
    (hy : y ∈ opSet omegaK (H 1 K A)) (hz : z ∈ opSet omegaK (H 1 K A)) (p : Paint) :
    Covered T K A (H 1 K A) (named T omegaK (H 1 K A) p x y z) y z α η :=
  subevent_sides K big base ha ha1 he tol test expanded lim hl px py pz hx hy hz (p := p)
    (fun _ h => h)

#print axioms covered_at
#print axioms subevent_sides
#print axioms sides
end ConcreteF.Confine
