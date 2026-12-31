import VecClipCarry
import SignedCutOffers

/-!
# All the positive inputs to a common average

The first component is the Euclidean length over all places. The other
components are the individual functions and the lengths on all cuts.
The size bound and the input drift bound are uniform in the number of
places. The common law is chosen only after all supports have been listed.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Positive
open Signed

variable {k S : Type*} [Field k] [Fintype S] (T : Table k)
  {f : S → T.Point → ℝ} {g : T.Point → ℝ}
  {X : S → Finset (Posn k)} {Y : Cut S → Finset (Posn k)}
  {τ L u ε ξ δ η : ℝ} {E : T.Active → Prop}

def pack (f : S → T.Point → ℝ) : Idx S → T.Point → ℝ :=
  combine (radial T f (fullCut S)) f (radial T f)

theorem pack_finite (a : Family T f X ξ) (i : Idx S) : FiniteVec T (pack T f i) := by
  rcases i with _|(j|C)
  · exact radial_finite T a.finite (fullCut S)
  · exact a.finite j
  · exact radial_finite T a.finite C

theorem pack_size (a : Family T f X ξ) :
    familySq T (weights S) (pack T f) ≤ 3 := by
  rw [familySq,packed_sum]
  change sqNorm T (radial T f (fullCut S)) +
    ((∑ j, sqNorm T (f j)) + 𝔼 C, sqNorm T (radial T f C)) ≤ 3
  have q (C : Cut S) : sqNorm T (radial T f C) ≤ 1 :=
    (rootNorm_sq T _).symm.le.trans
      (pow_le_one₀ (rootNorm_nn T _) (radial_norm T a.finite a.size C))
  have r : (𝔼 C, sqNorm T (radial T f C)) ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty (fun C _ => q C)
  linarith only [q (fullCut S),r,a.size]

theorem pack_drift (a : Family T f X ξ) (sub : ∀ C i, C i = true → Y C ⊆ X i)
    (hx : 0 ≤ ξ) (small : ξ ≤ ε^2/4) :
    ∃ d : Idx S → ℝ, wgt (weights S) (fun i => (d i)^2) ≤ (ε^2)^2 ∧
      ∀ i, Moves T (pack T f i) (normalizers X Y i) (d i) := by
  obtain ⟨r,hr,dr⟩ := a.motion
  refine ⟨combine 0 r (fun _ => ξ), ?_, ?_⟩
  · rw [packed_sum]
    change (0:ℝ)^2 + ((∑ j, (r j)^2) + 𝔼 _C : Cut S, ξ^2) ≤ _
    rw [Fintype.expect_const]
    linarith only [hr,pow_le_pow_left₀ hx small 2,sq_nonneg ξ]
  · rintro (_|(j|C))
    · change Moves T _ {1} 0
      intro p hp
      rw [Finset.mem_singleton.mp hp,shift_one,sub_self,rootNorm_zero]
    · exact dr j
    · exact family_moves T hx a sub C

structure Mixed (f : S → T.Point → ℝ) {P : Finset (Posn k)}
    (q : ↥P → ℝ) (Z D : Idx S → Finset (Posn k)) (ε : ℝ) : Prop where
  translation : ∃ r : Idx S → ℝ, wgt (weights S) (fun i => (r i)^2) ≤ (2*ε)^2 ∧
    ∀ i, Moves T (avgShift T q Subtype.val (pack T f i)) (Z i) (r i)
  normalizer : ∃ d : Idx S → ℝ, wgt (weights S) (fun i => (d i)^2) ≤ (5*ε)^2 ∧
    ∀ i, Moves T (avgShift T q Subtype.val (pack T f i)) (D i) (d i)

set_option maxHeartbeats 600000 in
theorem pack_common (Z P : ℕ → Finset (Posn k)) (U : ℕ → Finset (Posn k))
    {N : ℕ} (he : 0 < ε) (he1 : ε ≤ 1) (hn : 4 ≤ (N:ℝ)*ε^2)
    (hx : 0 ≤ ξ) (small : ξ ≤ ε^2/4)
    (a : Family T f X ξ) (sub : ∀ C i, C i = true → Y C ⊆ X i)
    (count : P = fun j => Common.productSet (Z (j+1)) (familyLen S))
    (one : ∀ j ≤ N, 1 ∈ Z j)
    (comm : ∀ j ≤ N, ∀ x ∈ Z j, ∀ y ∈ Z j, Commute x y)
    (inside : ∀ j < N, P j ⊆ Z j)
    (tr : ∀ j < N, ∀ p ∈ P j, ∀ x ∈ U j, x*p ∈ Z j)
    (nm : ∀ j < N, ∀ p ∈ P j, ∀ i, ∀ y ∈ normalizers X Y i, y*p*y⁻¹ ∈ Z j) :
    ∃ j < N, ∃ q : ↥(P j) → ℝ, IsLaw q ∧
      Mixed T f q (fun _ => U j) (normalizers X Y) ε := by
  subst P
  obtain ⟨j,hj,q,hq,x,y⟩ :=
    Common.common T (weights S) weights_nn (pack T f)
      (pack_finite T a) ((pack_size T a).trans (by norm_num))
      Z (fun j _ => U j) (fun _ => normalizers X Y) he he1 hn one comm inside
      (fun j hj p hp _ => tr j hj p hp) nm (fun _ _ => pack_drift T a sub hx small)
  exact ⟨j,hj,q,hq,x,y⟩

variable {P : Finset (Posn k)} {q : ↥P → ℝ} {Z D : Idx S → Finset (Posn k)}
  {sing : S → Finset (Posn k)} {requests : Cut S → Finset (Posn k)}

set_option maxHeartbeats 600000 in
theorem test_mixed (a : Family T f X ξ) (he : 0 ≤ ε)
    (dg : Moves T g P (2*ε)) (hP : P ⊆ Z initial) (req : Requests sing requests Z D)
    (avg : Mixed T f q Z D ε) :
    RadialTests T f g q Subtype.val sing requests ε := by
  obtain ⟨r,hr,mr⟩ := avg.translation
  obtain ⟨d,hd,md⟩ := avg.normalizer
  have db := (packed_le (fun i => sq_nonneg (r i)) hr).1
  have db' : r initial ≤ 2*ε := le_of_sq_le_sq db (by positivity)
  let cost (i : Idx S) := 2*|d i|+|r i|
  have both : wgt (weights S) (fun i => cost i ^ 2) ≤ (15*ε)^2 :=
    contract_budget d r hd hr
  obtain ⟨_,single,group⟩ := packed_le (fun i => sq_nonneg (cost i)) both
  have step (i : Idx S) (B : Finset (Posn k)) (cover : Contracts B (D i) (Z i)) :
      Moves T (avgShift T q Subtype.val (pack T f i)) B (cost i) :=
    contract_moves T (finiteVec_avgShift T q Subtype.val (pack_finite T a i))
      cover (md i) (mr i)
  refine ⟨fun p => dg _ p.property,
    fun p => (mr initial _ (hP p.property)).trans db',
    ⟨fun j => cost (oneAt j),single.trans ?_,fun j => step (oneAt j) (sing j) (req.1 j)⟩,
    ⟨fun C => cost (subset C),group,fun C => step (subset C) (requests C) (req.2 C)⟩⟩
  exact pow_le_pow_left₀ (by positivity) (by linarith only [he]) 2

theorem from_mixed (rates : Rates τ L u ε ξ δ η) (a : Family T f X ξ)
    (hg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (hq : IsLaw q) (dg : Moves T g P (2*ε))
    (hP : P ⊆ Z initial) (req : Requests sing requests Z D)
    (avg : Mixed T f q Z D ε)
    (sep : ∀ C, DisjointTest T E (requests C) (requests (complementCut C))
      (τ/(2*L)/32) (δ/10^6) u) :
    Result T E (radial T f (fullCut S)) g (fun j => avgShift T q Subtype.val (f j))
      sing τ (τ/(2*L)/32) δ η :=
  carry T rates a.finite a.pos a.size hg ng bg hq (test_mixed T a rates.he dg hP req avg) sep

#print axioms pack_drift
#print axioms pack_common
#print axioms test_mixed
#print axioms from_mixed
end ConcreteF.TriEnergy.Positive
