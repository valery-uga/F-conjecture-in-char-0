import SpectralMatch

/-!
# Uniform level separation for the amplitude words

The same bound controls a word and its inverse. Thus distinct radial
levels stay separated irrespective of the independent amplitude choices.
-/

open scoped Classical NumberField BigOperators
open ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed ConcreteF.CRT
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {k U : Type*} [Field k] {a b r : kˣ} {p : AbsoluteValue k ℝ}
    {n m d l i j : ℕ}

structure SizeAt (p : AbsoluteValue k ℝ) (a : kˣ) (n : ℕ) : Prop where
  bound : p (a:k) ≤ 2^n
  recip : p (a⁻¹:kˣ).val ≤ 2^n

theorem SizeAt.one (p : AbsoluteValue k ℝ) (n : ℕ) : SizeAt p 1 n := by
  constructor <;> simpa using (one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 2))

theorem SizeAt.inv (h : SizeAt p a n) : SizeAt p a⁻¹ n :=
  ⟨h.recip,by rw [inv_inv]; exact h.bound⟩

theorem SizeAt.mul (ha : SizeAt p a n) (hb : SizeAt p b m) :
    SizeAt p (a*b) (n+m) := by
  constructor
  · rw [Units.val_mul,map_mul,pow_add]
    exact mul_le_mul ha.bound hb.bound (p.nonneg _) (by positivity)
  rw [mul_inv_rev,Units.val_mul,map_mul,pow_add,mul_comm]
  exact mul_le_mul ha.recip hb.recip (p.nonneg _) (by positivity)

theorem SizeAt.pow (h : SizeAt p a n) (l : ℕ) (hl : l ≤ m) :
    SizeAt p (a^l) (n*m) := by
  have e {u : kˣ} (hu : p (u:k) ≤ 2^n) : p (u^l:kˣ).val ≤ 2^(n*m) := by
    rw [Units.val_pow_eq_pow_val,map_pow,pow_mul]
    exact (pow_le_pow_left₀ (p.nonneg _) hu l).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hl)
  refine ⟨e h.bound,?_⟩
  rw [← inv_pow]
  exact e h.recip

theorem size_prod (V : Finset U) (g : U → kˣ) (h : ∀ v, SizeAt p (g v) n) :
    SizeAt p (∏ v ∈ V, g v) (n*V.card) := by
  induction V using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact SizeAt.one _ _
  | @insert v V ne ih =>
    rw [Finset.prod_insert ne,Finset.card_insert_of_notMem ne,mul_add,mul_one,add_comm]
    exact (h _).mul ih

variable [Fintype U]

def radiusCost (U : Type*) [Fintype U] (d : ℕ) := 2*d*Fintype.card U

theorem size_ampWord (g : U → kˣ) (L : ℕ → ℕ)
    (hg : ∀ u, SizeAt p (g u) d)
    (j : ℕ) (a : Amp U L j) :
    SizeAt p (ampWord g L j a) (radiusCost U d * ∑ i ∈ Finset.range j, L i) := by
  induction j with
  | zero => exact SizeAt.one _ _
  | succ j ih =>
    let z : ((U → Fin (L j)) × (U → Fin (L j))) × Amp U L j := a
    have e (b : U → Fin (L j)) :
        SizeAt p (powerWord g (L j) b) (d*(L j)*Fintype.card U) := by
      rw [← Finset.card_univ]
      exact size_prod _ _ (fun u => (hg u).pow _ (b u).isLt.le)
    have b := ((e z.1.1).inv.mul (e z.1.2)).mul (ih z.2)
    rw [Finset.sum_range_succ,show
      radiusCost U d * ((∑ i ∈ Finset.range j, L i) + L j) =
        d*(L j)*Fintype.card U + d*(L j)*Fintype.card U +
          radiusCost U d * ∑ i ∈ Finset.range j, L i by unfold radiusCost; ring]
    exact b

theorem levels_apart (ha : SizeAt p a l) (hb : SizeAt p b l)
    (hr : 2 ≤ p r.val) (lim : n+2*l ≤ m)
    (hn : 0 < n) (lt : i < j) :
    p ((levelValue a r m i).val / (levelValue b r m j).val) ≤ (n:ℝ)⁻¹ := by
  have rp : 0 < p r.val := by linarith
  have scale : m*i + (n+2*l) ≤ m*j := by
    have e := Nat.mul_le_mul_left m (show i+1 ≤ j from lt)
    rw [Nat.mul_succ] at e
    omega
  have n2 : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have bnd : (n:ℝ) * p a.val * p (b⁻¹).val ≤ p r.val ^ (n+2*l) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hr _)
    have h := mul_le_mul n2 ha.bound (p.nonneg _) (by positivity)
    exact (mul_le_mul h hb.recip (p.nonneg _) (by positivity)).trans_eq
      (by rw [two_mul,pow_add,pow_add]; ring)
  have next : p r.val ^ (m*i) * ((n:ℝ) * p a.val * p (b⁻¹).val) ≤
      p r.val ^ (m*j) := by
    apply le_trans (mul_le_mul_of_nonneg_left bnd (pow_nonneg rp.le _))
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) scale
  rw [levelValue,levelValue,Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val,map_div₀,map_mul,map_mul,map_pow,map_pow]
  have pb := p.pos_iff.mpr b.ne_zero
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [Units.val_inv_eq_inv_val,map_inv₀] at next
  field_simp at next ⊢
  exact next

theorem size_of_depth {a : Groundˣ} (v : AllPlaces Ground)
    (hd : primeP ≤ d) (h : RatFunc.C a.val ∈ opSet omegaK d) :
    SizeAt (placeNorm v) a (scalarBound (d+1)) := by
  have le : (scalarBound (d+1):ℝ) ≤ 2 ^ (scalarBound (d+1)) :=
    by exact_mod_cast (Nat.lt_two_pow_self (n := scalarBound (d+1))).le
  refine ⟨(ground_at (hd.trans (Nat.le_succ _)) (opSet_mono _ (Nat.le_succ _) h) v).trans le,
    (ground_at (hd.trans (Nat.le_succ _)) ?_ v).trans le⟩
  rw [Units.val_inv_eq_inv_val,map_inv₀]
  exact opSet_inv h

#print axioms size_ampWord
#print axioms levels_apart
#print axioms size_of_depth
end ConcreteF.TriEnergy.Spectral
