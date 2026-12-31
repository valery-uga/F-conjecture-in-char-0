import CRTDepth
import SignedCutPack
import FRMomEnergyRow

/-!
# Contracting a scalar translation by simultaneous approximation

For a finite set P of places and A ⊆ P, approximate 1 at A and 0 at
the other places, avoiding zero exactly. The target translation may
be large outside A. One uniform depth allowance works for all the
tested parameters and all the cuts, including the empty cut.
-/

open scoped Classical NumberField BigOperators
open ConcreteF.CRT ConcreteF.Motions ExplicitCurve NumberField RationalSections
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed

abbrev Places := Finset (AllPlaces Ground)

def window (S : Places) (r : ℝ) (z : Ground) := ∀ v ∈ S, placeNorm v z ≤ r

def scalars (d : ℕ) : Finset Ground :=
  (opSet omegaK d).preimage RatFunc.C RatFunc.C_injective.injOn

def multipliers (d : ℕ) : Finset Groundˣ :=
  (scalars d).preimage Units.val Units.val_injective.injOn

def addWin (S : Places) (r : ℝ) (d : ℕ) := (scalars d).filter (window S r)

def mulWin (S A : Places) (t : ℝ) (d : ℕ) :=
  (multipliers d).filter fun x => window A t (x.val - 1) ∧ window S 2 x.val

theorem mem_addWin {S : Places} {r : ℝ} {d : ℕ} {z : Ground} :
    z ∈ addWin S r d ↔ RatFunc.C z ∈ opSet omegaK d ∧ window S r z := by
  rw [addWin, Finset.mem_filter, scalars, Finset.mem_preimage]

theorem mem_mulWin {S A : Places} {t : ℝ} {d : ℕ} {z : Groundˣ} :
    z ∈ mulWin S A t d ↔
      RatFunc.C (z:Ground) ∈ opSet omegaK d ∧ window A t (z.val-1) ∧ window S 2 z.val := by
  rw [mulWin,Finset.mem_filter,multipliers,Finset.mem_preimage,scalars,Finset.mem_preimage]

theorem ground_at {t : ℕ} {z : Ground} (ht : primeP ≤ t)
    (hz : RatFunc.C z ∈ opSet omegaK t) (v : AllPlaces Ground) :
    placeNorm v z ≤ (scalarBound t : ℝ) := by
  rcases v with v|v
  · have q := ground_arch ht hz v
    rw [InfinitePlace.norm_embedding_eq] at q
    exact q
  · exact ground_finite ht hz v

theorem precision_le {t x n : ℕ} (ht : primeP ≤ t) (tx : t ≤ x) (nx : n ≤ x) :
    (scalarBound t + 1) * n ≤ E x := by
  have min : 100 ≤ x := (show 100 ≤ 2^816 by decide +kernel).trans
    (primeP_large.le.trans (ht.trans tx))
  have base : 2 ≤ x := by omega
  exact (((scalarWithin ht tx).add (Within.start base (Nat.one_le_of_lt base))).mul
    (Within.start base nx)).pay (by omega)

theorem small_product {a b n : ℝ} (ha : a ≤ (((b+1)*n:ℝ))⁻¹)
    (hb : 0 ≤ b) (hn : 0 < n) : a*b ≤ n⁻¹ := by
  apply le_trans (mul_le_mul_of_nonneg_right ha hb)
  field_simp
  linarith

/-- The lists are the full bounded-depth windows. The output has depth
E(E(x)), with one further field operation for the contracted parameter. -/
theorem scalar_choice {x d n : ℕ} (hd : primeP ≤ d) (dx : d ≤ x)
    (hn : 0 < n) (nx : n ≤ x)
    {S A : Places} (sub : A ⊆ S)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ P x)
    {ρ t : ℝ} (pr : (n:ℝ)⁻¹ ≤ ρ) (pt : (n:ℝ)⁻¹ ≤ t)
    {z : Ground} (hz : z ∈ addWin A (ρ/4) d) :
    ∃ y ∈ mulWin S A t (E (E x)), y.val*z ∈ addWin S ρ (E (E x)+1) := by
  have nb : 0 < (n:ℝ) := by exact_mod_cast hn
  let e := (scalarBound d + 1) * n
  let target (v : AllPlaces Ground) : Ground := if v ∈ A then 1 else 0
  have targets (v) (_ : v ∈ S) : RatFunc.C (target v) ∈ opSet omegaK d := by
    unfold target
    split
    · rw [map_one]; exact opSet_one _ _
    · rw [map_zero]; exact opSet_zero _ _
  have ex : e ≤ P (E x) := (precision_le hd dx nx).trans (P.grows _)
  have ep : 0 < e := Nat.mul_pos (Nat.succ_pos _) hn
  have x1 : 1 ≤ x := primeP_prime.pos.trans_le (hd.trans dx)
  have bud : ({0} : Finset Ground).card ≤ P (E x) := by
    rw [Finset.card_singleton]
    exact (x1.trans (E.grows _)).trans (P.grows _)
  obtain ⟨y,avoid,hy,approx⟩ := weak_step hd (dx.trans (E.grows _)) ep ex S
    (fun v hv => (cap v hv).trans (P.mono (E.grows _))) target targets {0} bud
  have nz : y ≠ 0 := by simpa using avoid
  have ne : n ≤ e := Nat.le_mul_of_pos_left n (Nat.succ_pos _)
  have le : (e:ℝ)⁻¹ ≤ (n:ℝ)⁻¹ := inv_anti₀ nb (by exact_mod_cast ne)
  have le1 : (e:ℝ)⁻¹ ≤ 1 := le.trans
    (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n from hn)))
  have bound : window S 2 y := by
    intro v hv
    have tl : placeNorm v (target v) ≤ 1 := by
      unfold target
      split <;> simp
    have a := (placeNorm v).add_le (y-target v) (target v)
    rw [sub_add_cancel] at a
    linarith only [a,approx v hv,tl,le1]
  refine ⟨Units.mk0 y nz, mem_mulWin.mpr ⟨hy,?_,bound⟩, mem_addWin.mpr ⟨?_,?_⟩⟩
  · intro v hv
    have a := approx v (sub hv)
    simp only [target, if_pos hv] at a
    exact a.le.trans (le.trans pt)
  · rw [Units.val_mk0, map_mul]
    apply opSet_mul hy
    exact opSet_mono _ ((dx.trans (E.grows _)).trans (E.grows _)) (mem_addWin.mp hz).1
  · intro v hv
    rw [Units.val_mk0, map_mul]
    by_cases h : v ∈ A
    · have u := mul_le_mul (bound v hv) ((mem_addWin.mp hz).2 v h)
        ((placeNorm _).nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      linarith only [u,pr,inv_pos.mpr nb]
    have a := approx v hv
    simp only [target,if_neg h,sub_zero] at a
    have bz := ground_at hd (mem_addWin.mp hz).1 v
    refine (mul_le_mul_of_nonneg_left bz ((placeNorm v).nonneg y)).trans
      (le_trans ?_ pr)
    apply small_product _ (Nat.cast_nonneg _) nb
    simpa only [e,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using a.le

#print axioms scalar_choice
end ConcreteF.TriEnergy.Signed
