import FRAvg

/-!
# A common finite shift law for simultaneous period tests

Each digit in a product of finite intervals is used for one possible
carry. We estimate the change in any [0,1]-valued observation after
adding a carry by telescoping in that single digit. This law is fixed
before choosing a coloring or the poles that pass its tests.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

section Shift
variable {A k : Type*} [Fintype A] [AddCommMonoid k] {N : ℕ}

private theorem pole_telescoping {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (hg' : ∀ i, g i ≤ 1)
    (n : ℕ) :
    |𝔼 i : Fin n, (g (i.val+1) - g i.val)| ≤ 1 / (n:ℝ) := by
  have nen : |(n : ℝ)| = (n:ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun l => g (l+1) - g l),Finset.sum_range_sub,abs_div,
    nen]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith [hg n,hg' 0],by linarith [hg 0,hg' n]⟩) (Nat.cast_nonneg _)

private theorem pole_avg_abs {B : Type*} [Fintype B] [Nonempty B] {h : B → ℝ}
    {a : ℝ} (hh : ∀ i, |h i| ≤ a) : |𝔼 i, h i| ≤ a := by
  apply abs_le.mpr
  constructor
  · exact (Fintype.expect_const (ι := B) (-a)).symm.le.trans
      (expect_mono fun i => (abs_le.mp (hh i)).1)
  · exact (expect_mono (g := fun _ => a) fun i => (abs_le.mp (hh i)).2).trans
      (Fintype.expect_const _).le

def digitShift (offset : k) (D : A → k) (u : A → Fin N) : k :=
  offset + ∑ i, (u i).val • D i

/-- Adding one generator to the box law changes any unit-interval
observation by at most the reciprocal of the digit length. -/
theorem digit_drift [DecidableEq A] (offset : k) (D : A → k) (j : A)
    (F : k → ℝ) (hF : ∀ s, 0 ≤ F s) (hF' : ∀ s, F s ≤ 1) (hN : 0 < N) :
    |(𝔼 u : A → Fin N, F (digitShift offset D u + D j)) -
      (𝔼 u : A → Fin N, F (digitShift offset D u))| ≤ 1 / (N:ℝ) := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let B := {i : A // i ≠ j} → Fin N
  let e : (A → Fin N) ≃ Fin N × B := Equiv.piSplitAt j (fun _ => Fin N)
  let T := fun u : A → Fin N =>
    F (digitShift offset D u + D j) - F (digitShift offset D u)
  rw [← Finset.expect_sub_distrib]
  change |𝔼 u, T u| ≤ _
  have eq : (𝔼 u, T u) = (𝔼 b : B, 𝔼 x : Fin N, T (e.symm (x,b))) := by
    rw [← expect_swap, ← expect_prod' (fun x b => T (e.symm (x,b)))]
    exact Fintype.expect_equiv e _ _ fun u => (congrArg T (e.symm_apply_apply u)).symm
  rw [eq]
  apply pole_avg_abs
  intro b
  let base := offset + ∑ i ∈ Finset.univ.erase j, (e.symm (⟨0,hN⟩,b) i).val • D i
  have val (x : Fin N) : digitShift offset D (e.symm (x,b)) = base + x.val • D j := by
    have eqi (i : A) (hi : i ≠ j) : e.symm (x,b) i = e.symm (⟨0,hN⟩,b) i := by
      have q (y : Fin N) : e.symm (y,b) i = b ⟨i,hi⟩ :=
        congrFun (congrArg Prod.snd (e.apply_symm_apply (y,b))) ⟨i,hi⟩
      exact (q x).trans (q _).symm
    have eqj : e.symm (x,b) j = x :=
      congrArg Prod.fst (e.apply_symm_apply (x,b))
    unfold digitShift base
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),eqj,← add_assoc]
    apply congrArg (· + x.val • D j)
    apply congrArg (offset + ·)
    exact Finset.sum_congr rfl fun i hi =>
      congrArg (fun t : Fin N => t.val • D i) (eqi i (Finset.mem_erase.mp hi).1)
  let g (n : ℕ) := F (base + n • D j)
  have diff (x : Fin N) : T (e.symm (x,b)) = g (x.val+1) - g x.val := by
    simp only [T,val,g,add_smul,one_smul,add_assoc]
  simp only [diff]
  exact pole_telescoping (g := g) (fun _ => hF _) (fun _ => hF' _) N

end Shift

section Data
variable {R k J : Type*} [CommRing R] [Field k]

/-- All candidate increments at one place, including both lines.
b is a section of reduction on constants; for the combinatorial proof
the two indicated normalizations suffice. -/
structure PoleData (R k J : Type*) [CommRing R] [Field k] where
  b : R → k
  b0 : b 0 = 0
  b1 : b 1 = 1
  inc : J → k
  step : J → R

namespace PoleData

def carry (P : PoleData R k J) (d : R × J) : k :=
  P.b d.1 + P.inc d.2 - P.b (d.1 + P.step d.2)

variable [Fintype R] [Fintype J]
abbrev Word (R J : Type*) [Fintype R] := (R × J) → Fin (4 * Fintype.card R)
def shift (P : PoleData R k J) (offset : k) (a : Word R J) : k :=
  digitShift offset P.carry a

def mean (P : PoleData R k J) (offset : k) (F : k → ℝ) (r : R) : ℝ :=
  𝔼 a : Word R J, F (P.b r + P.shift offset a)

def passes (P : PoleData R k J) (offset : k) (F : k → ℝ) (j : J) : Prop :=
  ∀ (r : R) (a : Word R J), F (P.b r + P.shift offset a) =
    F (P.b r + P.shift offset a + P.inc j)

theorem drift (P : PoleData R k J) (offset : k) (F : k → ℝ)
    (hF : ∀ s, 0 ≤ F s) (hF' : ∀ s, F s ≤ 1) {j : J}
    (test : P.passes offset F j) (r : R) :
    |P.mean offset F (r + P.step j) - P.mean offset F r| ≤
      1 / (4 * (Fintype.card R : ℝ)) := by
  let G (s : k) := F (P.b (r + P.step j) + s)
  have hN : 0 < 4 * Fintype.card R := Nat.mul_pos (by decide) Fintype.card_pos
  have d := digit_drift offset P.carry (r,j) G (fun _ => hF _) (fun _ => hF' _) hN
  have eq (a : Word R J) : G (digitShift offset P.carry a + P.carry (r,j)) =
      F (P.b r + P.shift offset a) := by
    rw [test r a]
    unfold G shift
    apply congrArg F
    rw [carry]
    dsimp
    abel
  simp only [eq,Nat.cast_mul,Nat.cast_ofNat] at d
  rw [abs_sub_comm]
  exact d

/-- If each carry and the offset are in an additive subgroup (the
local congruence ideal in the application), the entire law lies in it. -/
theorem shift_mem (P : PoleData R k J) (offset : k) (I : AddSubgroup k)
    (h₀ : offset ∈ I) (hc : ∀ d, P.carry d ∈ I) (a : Word R J) :
    P.shift offset a ∈ I :=
  I.add_mem h₀ (I.sum_mem fun d _ => I.nsmul_mem (hc d) _)

end PoleData
end Data

#print axioms digit_drift
#print axioms PoleData.drift
#print axioms PoleData.shift_mem
end ConcreteF.Final
