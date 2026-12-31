import SignedCut
import VecClipDisjoint

/-!
# Packing signed vectors and all cuts for one simultaneous average

Use unit weights on b and every singleton, and uniform probability
weights on all subsets. The input size is at most three in squared norm.
The two dilation hypotheses give the input bound on normalizer drifts.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Signed

abbrev Idx (S : Type*) := Unit ⊕ (S ⊕ Cut S)

variable {S I : Type*} [Fintype S] [Fintype I]

def initial : Idx S := .inl ()
def oneAt (j : S) : Idx S := .inr (.inl j)
def subset (C : Cut S) : Idx S := .inr (.inr C)

def combine {Y : Type*} (v : Y) (s : S → Y) (c : Cut S → Y) : Idx S → Y :=
  Sum.elim (fun _ => v) (Sum.elim s c)

def weights (S : Type*) [Fintype S] : Idx S → ℝ :=
  combine 1 (fun _ => 1) (fun _ => (Fintype.card (Cut S) : ℝ)⁻¹)

theorem weights_nn (i : Idx S) : 0 ≤ weights S i := by
  rcases i with _|(_|_)
  · exact zero_le_one
  · exact zero_le_one
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)

theorem packed_sum (F : Idx S → ℝ) :
    wgt (weights S) F = F initial + ((∑ j, F (oneAt j)) + 𝔼 C, F (subset C)) := by
  rw [wgt, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul, Finset.mul_sum]
  simp only [weights,combine,Sum.elim_inl,Sum.elim_inr,one_mul,Fintype.sum_unique,
    initial,oneAt,subset]

theorem packed_le {F : Idx S → ℝ} (nn : ∀ i, 0 ≤ F i)
    {b : ℝ} (le : wgt (weights S) F ≤ b) :
    F initial ≤ b ∧ (∑ j, F (oneAt j)) ≤ b ∧ (𝔼 C, F (subset C)) ≤ b := by
  rw [packed_sum] at le
  have p := nn initial
  have q : 0 ≤ ∑ j, F (oneAt j) := Finset.sum_nonneg fun _ _ => nn _
  have r : 0 ≤ 𝔼 C, F (subset C) := Finset.expect_nonneg fun _ _ => nn _
  exact ⟨by linarith,by linarith,by linarith⟩

variable {k : Type*} [Field k] (T : Table k)
    {b g : T.Point → ℝ} {c : S → T.Point → ℝ} {ξ ε : ℝ}

def vectors (b : T.Point → ℝ) (c : S → T.Point → ℝ) : Idx S → T.Point → ℝ :=
  combine b c (part T c)

theorem input_finite (a : Input T b g c ξ) (i : Idx S) : FiniteVec T (vectors T b c i) := by
  rcases i with _|(j|C)
  · exact a.fb
  · exact a.fc j
  · exact finite_part T a.fc C

theorem input_size (a : Input T b g c ξ) :
    familySq T (weights S) (vectors T b c) ≤ 3 := by
  rw [familySq, packed_sum]
  change sqNorm T b + ((∑ j, sqNorm T (c j)) + 𝔼 C, sqNorm T (part T c C)) ≤ 3
  have f : sqNorm T b ≤ 1 := by
    rw [← rootNorm_sq]
    exact pow_le_one₀ (rootNorm_nn _ _) a.bb
  have r : (𝔼 C, sqNorm T (part T c C)) ≤ 1 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro C _
    rw [← rootNorm_sq]
    exact pow_le_one₀ (rootNorm_nn _ _) (a.cuts C)
  linarith only [f,r,a.size]

/-- Quantitative form of equation (8). The nonnegative bounds d(j) and ξ
apply to all the members of the respective lists. -/
structure Normalized (c : S → T.Point → ℝ) (ξ : ℝ)
    (D : S → Finset (Posn k)) (H : Cut S → Finset (Posn k)) : Prop where
  single : ∃ r : S → ℝ, (∑ j, r j ^ 2) ≤ ξ^2 ∧ ∀ j, Moves T (c j) (D j) (r j)
  cut : ∀ C, Moves T (part T c C) (H C) ξ

/-- The identity in the first list avoids a spurious input drift condition on b. -/
def normalizers (D : S → Finset (Posn k)) (H : Cut S → Finset (Posn k)) :
    Idx S → Finset (Posn k) := combine {1} D H

theorem packed_drift {D : S → Finset (Posn k)} {H : Cut S → Finset (Posn k)}
    (b : T.Point → ℝ) (a : Normalized T c ξ D H)
    (hx : 0 ≤ ξ) (small : ξ ≤ ε^2/4) :
    ∃ d : Idx S → ℝ, wgt (weights S) (fun i => (d i)^2) ≤ (ε^2)^2 ∧
      ∀ i, Moves T (vectors T b c i) (normalizers D H i) (d i) := by
  obtain ⟨r,hr,dr⟩ := a.single
  refine ⟨combine 0 r (fun _ => ξ), ?_, ?_⟩
  · rw [packed_sum]
    change (0:ℝ)^2 + ((∑ j, (r j)^2) + 𝔼 _C : Cut S, ξ^2) ≤ _
    rw [Fintype.expect_const]
    linarith only [hr, pow_le_pow_left₀ hx small 2, sq_nonneg ξ]
  · rintro (_|(j|C))
    · change Moves T b {1} 0
      intro p hp
      rw [Finset.mem_singleton.mp hp, shift_one, sub_self, rootNorm_zero]
    · exact dr j
    · exact a.cut C

/-- A test can be a normalizer itself, or it can contract into the
translation list under a normalizer. Both scaling and inverse scaling
are handled by the same group equality. -/
def Contracts (P D U : Finset (Posn k)) : Prop :=
  ∀ y ∈ P, y ∈ D ∨ ∃ x ∈ D, ∃ z ∈ U, x*y = z*x

theorem contract_moves {P D U : Finset (Posn k)} {f : T.Point → ℝ}
    (hf : FiniteVec T f) (rel : Contracts P D U) {d r : ℝ}
    (hd : Moves T f D d) (hr : Moves T f U r) : Moves T f P (2*|d|+|r|) := by
  intro y hy
  rcases rel y hy with a|⟨x,hx,z,hz,eq⟩
  · linarith only [hd y a,le_abs_self d,abs_nonneg d,abs_nonneg r]
  · exact (shift_contraction T hf eq).trans (add_le_add
      (mul_le_mul_of_nonneg_left ((hd _ hx).trans (le_abs_self _)) (by norm_num))
      ((hr _ hz).trans (le_abs_self _)))

theorem contract_sq (d r : ℝ) : (2*|d|+|r|)^2 ≤ 6*d^2 + 3*r^2 := by
  have q := sq_nonneg (|d|-|r|)
  rw [sub_sq,sq_abs,sq_abs] at q
  rw [add_sq,mul_pow,sq_abs,sq_abs]
  linarith only [q]

theorem contract_budget (d r : Idx S → ℝ) (de : wgt (weights S) (fun i => (d i)^2) ≤ (5*ε)^2)
    (re : wgt (weights S) (fun i => (r i)^2) ≤ (2*ε)^2) :
    wgt (weights S) (fun i => (2*|d i|+|r i|)^2) ≤ (15*ε)^2 := by
  refine le_trans (wgt_mono weights_nn (fun i => contract_sq (d i) (r i))) ?_
  rw [wgt_add _ (fun i => 6*(d i)^2) (fun i => 3*(r i)^2), mul_wgt, mul_wgt]
  linarith only [de,re,sq_nonneg ε]

#print axioms input_size
#print axioms packed_drift
#print axioms contract_budget
end ConcreteF.TriEnergy.Signed
