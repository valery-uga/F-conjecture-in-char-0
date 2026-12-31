import VecClipRaw
import VecBasicNorm

/-!
# Finite recurrence for positive levels

This proves the bound (u+N^(-1/2))²/τ² in Note I §3. We use the
disjointness of translated test events to choose one translate of small
restricted energy. All translates act on the full position variable.
-/

open scoped Classical
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k] (T : Table k)
    {A : Type*} [Fintype A] [Nonempty A]
    {f : T.Point → ℝ} {τ u : ℝ}

def coreMask (E : T.Active → Prop) (f : T.Point → ℝ) := indicator T E * f

theorem finite_coreMask (E : T.Active → Prop) (f : T.Point → ℝ) :
    FiniteVec T (coreMask T E f) :=
  (finiteVec_indicator T E).of_zero (fun i hi => by simp only [coreMask,Pi.mul_apply,hi,zero_mul])

theorem sqNorm_coreMask (E : T.Active → Prop) (f : T.Point → ℝ) :
    sqNorm T (coreMask T E f) = T.energyOn E f := by
  rw [sqNorm_rows T T.core _ (fun i hi => by
      simp only [coreMask,Pi.mul_apply,indicator_support T E i hi,zero_mul])]
  apply Finset.sum_congr rfl
  intro i _
  change T.wt i * (indicator T E (row T T.core i) * f _) ^ 2 =
    T.wt i * flag (E i) * (f _) ^ 2
  rw [indicator_at]
  by_cases h : E i <;> simp [h,row]

theorem rootNorm_coreMask_le (E : T.Active → Prop) (hf : FiniteVec T f) :
    rootNorm T (coreMask T E f) ≤ rootNorm T f := by
  apply rootNorm_mono T (finite_coreMask _ _ _) hf
  intro i
  rw [coreMask,Pi.mul_apply,abs_mul]
  have he : |indicator T E i| ≤ 1 := by
    unfold indicator flag
    split <;> norm_num
  exact mul_le_of_le_one_left (abs_nonneg _) he

theorem local_level_le (E : T.Active → Prop)
    (level : ∀ i, E i → τ ≤ f (row T T.core i)) (ht : 0 < τ) :
    mass T.wt E * τ^2 ≤ T.energyOn E f := by
  have eq : (fun i => E i ∧ τ ≤ f (row T T.core i)) = E :=
    funext fun i => propext ⟨And.left,fun h => ⟨h,level i h⟩⟩
  simpa only [eq] using high_on_event T E f ht

theorem recurrence (E : T.Active → Prop) (s : A → Posn k)
    (hf : FiniteVec T f) (bf : rootNorm T f ≤ 1) (ht : 0 < τ)
    (disj : T.distributed s E)
    (drift : ∀ a, rootNorm T (shift T (s a) f-f) ≤ u)
    (level : ∀ i, E i → τ ≤ f (row T T.core i)) :
    mass T.wt E ≤ (u + (Real.sqrt (Fintype.card A : ℝ))⁻¹)^2 / τ^2 := by
  have e := T.energy_disjoint E (clipSqFinite T hf) s disj
  have p : (0:ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have small : ∑ a, T.energyOn E (shift T (s a) f) ≤
      ∑ _a : A, (Fintype.card A : ℝ)⁻¹ := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ p.ne']
    exact e.trans ((rootNorm_sq T f).symm.le.trans (pow_le_one₀ (rootNorm_nn T f) bf))
  obtain ⟨a,_,sa⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty small
  have move : rootNorm T (coreMask T E (f-shift T (s a) f)) ≤ u := by
    apply (rootNorm_coreMask_le T E (hf.sub (hf.shift (s a)))).trans
    rw [rootNorm_sub_comm]
    exact drift a
  have low : rootNorm T (coreMask T E (shift T (s a) f)) ≤
      (Real.sqrt (Fintype.card A : ℝ))⁻¹ := by
    rw [rootNorm,sqNorm_coreMask,← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt sa
  have bound := (rootNorm_add_le T
    (finite_coreMask T E (f-shift T (s a) f))
    (finite_coreMask T E (shift T (s a) f))).trans (add_le_add move low)
  have eq : coreMask T E (f-shift T (s a) f) + coreMask T E (shift T (s a) f)
      = coreMask T E f := by rw [coreMask,coreMask,coreMask,mul_sub,sub_add_cancel]
  rw [eq] at bound
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  apply (local_level_le T E level ht).trans
  rw [← sqNorm_coreMask, ← rootNorm_sq]
  exact pow_le_pow_left₀ (rootNorm_nn T _) bound 2

/-- A point misses if no nonidentity index pair returns it to the event
by the specified difference. The translated point need not stay in the core. -/
def noReturn (E : T.Active → Prop) (s : A → Posn k) (i : T.Active) : Prop :=
  E i ∧ ∀ a b : A, a ≠ b → ∀ j, E j →
      T.act (s b * (s a)⁻¹) (row T T.core i) ≠ row T T.core j

omit [Fintype A] [Nonempty A] in
theorem noReturn_disjoint (E : T.Active → Prop) (s : A → Posn k)
    (F : T.Active → Prop) (sub : ∀ i, F i → noReturn T E s i) : T.distributed s F := by
  intro a b i j hi hj eq
  by_contra ne
  apply (sub i hi).2 a b ne j (sub j hj).1
  rw [Table.act_mul,Equiv.Perm.mul_apply,eq,← Equiv.Perm.mul_apply,
    ← Table.act_mul,mul_inv_cancel,Table.act_one]
  rfl

theorem noReturn_le (E : T.Active → Prop) (s : A → Posn k)
    (hf : FiniteVec T f) (bf : rootNorm T f ≤ 1) (ht : 0 < τ)
    (drift : ∀ a, rootNorm T (shift T (s a) f-f) ≤ u) :
    mass T.wt (fun i => noReturn T E s i ∧ τ ≤ f (row T T.core i)) ≤
        (u + (Real.sqrt (Fintype.card A : ℝ))⁻¹)^2 / τ^2 :=
  recurrence T _ s hf bf ht (noReturn_disjoint T E s _ (fun _ h => h.1)) drift (fun _ h => h.2)

#print axioms recurrence
#print axioms noReturn_disjoint
#print axioms noReturn_le
end ConcreteF.TriEnergy
