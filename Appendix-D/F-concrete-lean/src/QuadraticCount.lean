import QuadraticReturn

/-!
# A first return and the quadratic exclusion

The base vector need not be large everywhere. Its coverage error
is added once, independently of the number of sampled base motions.
The multiplicative samples enter quadratically only in the allowance
assigned to a single transverse pair.
-/
open scoped Classical
open ExplicitCurve (E P)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.Child
open ConcreteF.TriEnergy.Signed (atCore allMul)
open ConcreteF.TriEnergy.Residual.FixedField (sites width)
open ConcreteF.JointWindow (UnitVector Across Near)
open ConcreteF.Quadratic
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)
    (p : b.scales.Draw) (j : TripleIndex)
    {t k d : ℕ} {δ ν τ : ℝ} {f g : T.Point → ℝ}

def pairLoss (δ ν : ℝ) := δ/(8*(reps δ ν:ℝ)^2)

theorem pair_price (dp : 0 < δ) (d1 : δ ≤ 1) (np : 0 < ν) :
    pairLoss δ ν ≤ 1 ∧ (reps δ ν:ℝ)^2 * (2*(4*pairLoss δ ν)) = δ := by
  have l : (1:ℝ) ≤ reps δ ν := by exact_mod_cast reps_pos dp np
  have pl := zero_lt_one.trans_le l
  constructor
  · rw [pairLoss,div_le_iff₀ (by positivity)]
    linarith only [d1,one_le_pow₀ l (n:=2)]
  unfold pairLoss
  field_simp
  norm_num

theorem quad_count (big : primeP ≤ t) (low : t ≤ k) (seed : b.seedDepth ≤ k)
    (later : quadBoard k ≤ b.boardDepth) (bd : primeP ≤ d) (room : E d+5 ≤ k)
    (dp : 0 < δ) (d1 : δ ≤ 1) (np : 0 < ν) (few : reps δ ν ≤ P d)
    (per : (t:ℝ)⁻¹ ≤ pairLoss δ ν) (tp : (t:ℝ)⁻¹ ≤ τ) (t1 : τ ≤ 1)
    (hg : UnitVector T g) (move : Near T g (b.baseAction p j) (sites d) (width d) (E d+1) (rate δ ν))
    (unit : UnitVector T f) (dr : Across T f (Row.motion (b.quadraticDir p j))
      (sites k) (k:ℝ)⁻¹ (quadDepth k) (E t:ℝ)⁻¹) :
    mass T.wt (fun i => b.fromSide p j i ∧ ν ≤ atCore T g i ∧ τ ≤ atCore T f i) ≤ 2*δ := by
  obtain ⟨r,ok,diff⟩ := samples bd few
  obtain ⟨top,price⟩ := pair_price dp d1 np
  have err : 0 ≤ 4*pairLoss δ ν := by unfold pairLoss; positivity
  refine le_trans (ChildSide.first_return (f:=f) (τ:=τ) (reps_pos dp np)
    (fun i => b.baseAction p j (r i)) hg np (returns_bound dp d1 np)
    (fun i => move _ (ok i)) (b.fromSide p j) err ?_) ?_
  · intro i l ne
    obtain ⟨sign,cost⟩ := diff i l ne
    have eq : b.baseAction p j (r i) * (b.baseAction p j (r l))⁻¹ =
        b.baseAction p j (r i * (r l)⁻¹) := product _ _ _ _
    rw [eq]
    exact (b.quad_pair p j big low seed later (bd.trans (E.grows _)) room cost sign
      per top tp t1 unit dr).trans_eq (by ring)
  rw [price,two_mul]

theorem quad_total (big : primeP ≤ t) (low : t ≤ k) (seed : b.seedDepth ≤ k)
    (later : quadBoard k ≤ b.boardDepth) (bd : primeP ≤ d) (room : E d+5 ≤ k)
    (dp : 0 < δ) (d1 : δ ≤ 1) (np : 0 < ν) (few : reps δ ν ≤ P d)
    (per : (t:ℝ)⁻¹ ≤ pairLoss δ ν) (tp : (t:ℝ)⁻¹ ≤ τ) (t1 : τ ≤ 1)
    (hg : UnitVector T g) (move : Near T g (b.baseAction p j) (sites d) (width d) (E d+1) (rate δ ν))
    (cover : mass T.wt (fun i => b.fromSide p j i ∧ b.enriched p j i ∧ atCore T g i < ν) ≤ δ)
    (unit : UnitVector T f) (dr : Across T f (Row.motion (b.quadraticDir p j))
      (sites k) (k:ℝ)⁻¹ (quadDepth k) (E t:ℝ)⁻¹) :
    mass T.wt (fun i => b.fromSide p j i ∧ b.enriched p j i ∧ τ ≤ atCore T f i) ≤ 3*δ := by
  have h := b.quad_count p j big low seed later bd room dp d1 np few per tp t1 hg move unit dr
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn cover h).trans_eq (by ring))
  intro i e
  rcases lt_or_ge (atCore T g i) ν with lo|hi
  · exact .inl ⟨e.1,e.2.1,lo⟩
  exact .inr ⟨e.1,hi,e.2.2⟩

#print axioms quad_total
end ConcreteF.Windows.Second
