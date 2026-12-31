import SignedCutPack

/-!
# From the common average to the signed-cut tests

The two independent squared drift budgets are split into the initial,
singleton and cut terms. The common support is only required to be
among the initial translation tests.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Signed

variable {k : Type*} [Field k] (T : Table k) {S : Type*} [Fintype S]
   {b g : T.Point → ℝ} {c : S → T.Point → ℝ} {P : Finset (Posn k)} {q : ↥P → ℝ}
   {X Y : Idx S → Finset (Posn k)} {ξ ε : ℝ}
   {sing : S → Finset (Posn k)} {requests : Cut S → Finset (Posn k)}

structure AverageData (b : T.Point → ℝ) (c : S → T.Point → ℝ)
    {P : Finset (Posn k)} (q : ↥P → ℝ) (X Y : Idx S → Finset (Posn k)) (ε : ℝ) : Prop where
  translation : ∃ r : Idx S → ℝ, wgt (weights S) (fun i => (r i)^2) ≤ (2*ε)^2 ∧
    ∀ i, Moves T (avgShift T q Subtype.val (vectors T b c i)) (X i) (r i)
  normalizer : ∃ d : Idx S → ℝ, wgt (weights S) (fun i => (d i)^2) ≤ (5*ε)^2 ∧
    ∀ i, Moves T (avgShift T q Subtype.val (vectors T b c i)) (Y i) (d i)

def Requests (sing : S → Finset (Posn k)) (requests : Cut S → Finset (Posn k))
    (X Y : Idx S → Finset (Posn k)) : Prop :=
  (∀ j, Contracts (sing j) (Y (oneAt j)) (X (oneAt j))) ∧
  (∀ C, Contracts (requests C) (Y (subset C)) (X (subset C)))

set_option maxHeartbeats 640000 in
theorem tested_of_average (a : Input T b g c ξ) (he : 0 ≤ ε)
    (dg : Moves T g P (2*ε)) (hP : P ⊆ X initial) (req : Requests sing requests X Y)
    (avg : AverageData T b c q X Y ε) :
    Tested T b g c q Subtype.val sing requests ε := by
  obtain ⟨r,hr,mr⟩ := avg.translation
  obtain ⟨d,hd,md⟩ := avg.normalizer
  have db := (packed_le (fun i => sq_nonneg (r i)) hr).1
  have db' : r initial ≤ 2*ε := le_of_sq_le_sq db (by positivity)
  let cost (i : Idx S) := 2*|d i|+|r i|
  have both : wgt (weights S) (fun i => cost i ^ 2) ≤ (15*ε)^2 :=
    contract_budget d r hd hr
  obtain ⟨_,one,many⟩ := packed_le (fun i => sq_nonneg (cost i)) both
  have step (i : Idx S) (B : Finset (Posn k)) (cover : Contracts B (Y i) (X i)) :
      Moves T (avgShift T q Subtype.val (vectors T b c i)) B (cost i) :=
    contract_moves T (finiteVec_avgShift T q Subtype.val (input_finite T a i))
      cover (md i) (mr i)
  refine ⟨fun p => dg _ p.property,
    fun p => (mr initial _ (hP p.property)).trans db',
    ⟨fun j => cost (oneAt j),one.trans ?_,fun j => step (oneAt j) (sing j) (req.1 j)⟩,
    ⟨fun C => cost (subset C),many,fun C => step (subset C) (requests C) (req.2 C)⟩⟩
  exact pow_le_pow_left₀ (by positivity) (by linarith only [he]) 2

/-- A simultaneous average giving the estimates (1) suffices, once the
group factorization data and the disjoint-place comparison are supplied. -/
theorem from_average {τ L u δ η : ℝ} {E : T.Active → Prop}
    (rates : Rates τ L u ε ξ δ η) (a : Input T b g c ξ) (hq : IsLaw q)
    (dg : Moves T g P (2*ε)) (hP : P ⊆ X initial) (req : Requests sing requests X Y)
    (avg : AverageData T b c q X Y ε)
    (sep : ∀ C, DisjointTest T E (requests C) (requests (complementCut C))
      (τ/(2*L)/32) (δ/10^6) u) :
    Result T E b g (fun j => |avgShift T q Subtype.val (c j)|)
      sing τ (τ/(2*L)/32) δ η :=
  single_place T rates a hq (tested_of_average T a rates.he dg hP req avg) sep

#print axioms tested_of_average
#print axioms from_average
end ConcreteF.TriEnergy.Signed
