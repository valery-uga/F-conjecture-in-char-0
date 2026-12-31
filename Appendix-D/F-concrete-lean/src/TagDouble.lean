import TagSecondAdd

/-! Joint additive families across a finite list of certificate choices. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.TriEnergy.Signed (atCore)
open ExplicitCurve (H E P Size count repeatFn)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {h : RatFunc Ground} {r s n d x b j : ℕ} {τ δ η : ℝ}
    {B : T.Active → Prop} {I : Type}

def DoubleSupply (T : Table Ground) (B : T.Active → Prop) (h : RatFunc Ground) (r n : ℕ) (τ δ η : ℝ) :=
  ∃ f : ↥(sites r) → T.Point → ℝ, placed T h r n r η f ∧ placed T 1 r n r η f ∧ mass T.wt (emptyAt T B f τ) ≤ δ

theorem DoubleSupply.later (a : DoubleSupply T B h r n τ δ η) (big : primeP ≤ r) (le : r ≤ s) (dn : d ≤ n) :
    DoubleSupply T B h s d τ δ η := by
  obtain ⟨f,hf,hg,exc⟩ := a
  exact ⟨_,hf.lift le (primeP_prime.pos.trans_le big) le dn,hg.lift le (primeP_prime.pos.trans_le big) le dn,
    pad_cover le (fun _ z => z) le_rfl exc⟩

def DoubleDelayed (T : Table Ground) (B : T.Active → Prop) (h : RatFunc Ground)
    (j x : ℕ) (τ δ η : ℝ) :=
  ∀ (K : Size) (b : ℕ), x ≤ b → H j K b ≤ actionDepth →
    ∃ r, b ≤ r ∧ K r ≤ H j K b ∧ DoubleSupply T B h r (K r) τ δ η

variable {A : I → T.Active → Prop}

theorem double_list (all : ∀ i, DoubleDelayed T (A i) h j x τ δ η)
    (K : Size) (big : primeP ≤ x) (l : List I) (le : x ≤ b)
    (room : Bill j K l.length b ≤ actionDepth) :
    ∃ r, b ≤ r ∧ K r ≤ Bill j K l.length b ∧ ∀ i ∈ l, DoubleSupply T (A i) h r (K r) τ δ η := by
  induction l generalizing b with
  | nil => exact ⟨b,le_rfl,le_rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨c,bc,paid,w⟩ := all i (Bill j K l.length) b le room
    obtain ⟨r,cr,kr,other⟩ := ih (le.trans bc) (paid.trans room)
    refine ⟨r,bc.trans cr,kr.trans paid,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|e
    · exact w.later (big.trans (le.trans bc)) cr kr
    exact other k e

theorem double_collect [Fintype I] [Nonempty I] (all : ∀ i, DoubleDelayed T (A i) h j x τ δ η)
    (big : primeP ≤ x) (many : Fintype.card I ≤ count x)
    (hit : ∀ i, 0 < T.wt i → B i → ∃ k, A k i) :
    DoubleDelayed T B h (j+1) x (τ/(Fintype.card I:ℝ)) ((Fintype.card I:ℝ)*δ) η := by
  intro K b le room
  let l := (Finset.univ : Finset I).toList
  have bound : l.length ≤ count b := by simpa [l] using many.trans (ExplicitCurve.count_mono le)
  have bill : Bill j K l.length b ≤ H (j+1) K b :=
    ExplicitCurve.repeat_level (H j) (ExplicitCurve.srefl K) bound b
  obtain ⟨r,br,kr,supply⟩ := double_list all K big l le (bill.trans room)
  choose f fam cn cov using fun i => supply i (by simp [l])
  have z : ∀ i, Positive.Family T (f i) (Positive.singles (Row.motion h) (sites r) (K r) r) η := fam
  refine ⟨r,br,kr.trans bill,blend T f,blend_family z,blend_family cn,?_⟩
  have cost := mass_exists_le T.wt T.wt_nn (fun k => emptyAt T (A k) (f k) τ)
  refine (ConcreteF.Pencil.mass_pos T.wt_nn ?_).trans (cost.trans ?_)
  · rintro i pos ⟨on,no⟩
    obtain ⟨k,hk⟩ := hit i pos on
    refine ⟨k,hk,?_⟩
    rintro ⟨v,hv⟩
    exact no ⟨v,(div_le_div_of_nonneg_right hv (Nat.cast_nonneg _)).trans
      (blend_high z k v (row T T.core i))⟩
  refine (Finset.sum_le_sum (fun k _ => cov k)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

section
variable {C : T.Active → Prop} {τ' δ' : ℝ}
theorem DoubleDelayed.enlarge (a : DoubleDelayed T C h j b τ δ η)
    (ex : mass T.wt (fun i => B i ∧ ¬C i) ≤ δ') :
    DoubleDelayed T B h j b τ (δ+δ') η := by
  intro K d bd room
  obtain ⟨r,dr,c,f,hf,hg,bad⟩ := a K d bd room
  refine ⟨r,dr,c,f,hf,hg,(mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn bad ex)⟩
  rintro i ⟨on,no⟩
  by_cases hi : C i
  · exact .inl ⟨hi,no⟩
  exact .inr ⟨on,hi⟩

theorem DoubleDelayed.relax (a : DoubleDelayed T B h j b τ δ η)
    (lo : τ' ≤ τ) (hi : δ ≤ δ') : DoubleDelayed T B h j b τ' δ' η := by
  intro K d bd room
  obtain ⟨r,dr,c,f,hf,hg,bad⟩ := a K d bd room
  exact ⟨r,dr,c,f,hf,hg,(mass_mono T.wt_nn (fun _ i =>
    ⟨i.1,fun ⟨v,hv⟩ => i.2 ⟨v,lo.trans hv⟩⟩)).trans (bad.trans hi)⟩

theorem double_void (no : ∀ i, ¬B i) (nn : 0 ≤ δ) :
    DoubleDelayed T B h j b τ δ η := by
  intro K d bd room
  refine ⟨d,le_rfl,ExplicitCurve.pays_call (H j) K d,fun _ => (0:T.Point → ℝ),
    ⟨fun _ => finiteVec_zero T,fun _ => le_rfl,?_,fun _ => 0,?_,?_⟩,?_,?_⟩
  · simp [sqNorm_zero]
  · simpa using sq_nonneg η
  · intro i a _
    rw [shift_zero,sub_self,rootNorm_zero]
  · refine ⟨fun _ => finiteVec_zero T,fun _ => le_rfl,?_,fun _ => 0,?_,?_⟩
    · simp [sqNorm_zero]
    · simpa using sq_nonneg η
    · intro i a _
      rw [shift_zero,sub_self,rootNorm_zero]
  simpa [mass,emptyAt,no,flag] using nn

end

#print axioms double_collect
end ConcreteF.Windows.Regular
