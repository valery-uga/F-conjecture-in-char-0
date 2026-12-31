import GroupDelay

/-! The full quadratic family may be tested after a finite continuation. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Good Bdd gT)
open ExplicitCurve (H E P Size count)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1250000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular (p100 bothAt emptyAt pad_cover)
variable {T : Table Ground} {p u b n d s r j : ℕ} {x : ℕ} {τ δ η : ℝ}
  {B : T.Active → Prop}

open Regular (Bill blend blend_family blend_high)
variable {I : Type} {A : I → T.Active → Prop}

theorem full_list (all : ∀ i, FullDelayed T (A i) j x τ δ η)
    (K : Size) (big : primeP ≤ x) (l : List I) (le : x ≤ b)
    (room : Bill j K l.length b ≤ actionDepth) :
    ∃ r, b ≤ r ∧ K r ≤ Bill j K l.length b ∧ ∀ i ∈ l, Full T (A i) r (K r) τ δ η := by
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

theorem full_collect [Fintype I] [Nonempty I] (all : ∀ i, FullDelayed T (A i) j x τ δ η)
    (big : primeP ≤ x) (many : Fintype.card I ≤ count x)
    (hit : ∀ i, 0 < T.wt i → B i → ∃ k, A k i) :
    FullDelayed T B (j+1) x (τ/(Fintype.card I:ℝ)) ((Fintype.card I:ℝ)*δ) η := by
  intro K b le room
  let l := (Finset.univ : Finset I).toList
  have bound : l.length ≤ count b := by simpa [l] using many.trans (ExplicitCurve.count_mono le)
  have bill : Bill j K l.length b ≤ H (j+1) K b :=
    ExplicitCurve.repeat_level (H j) (ExplicitCurve.srefl K) bound b
  obtain ⟨r,br,kr,supply⟩ := full_list all K big l le (bill.trans room)
  choose f fam cov using fun i => supply i (by simp [l])
  have z : ∀ i, Positive.Family T (f i) (fun i : ↥(sites r) => tests false false i.val (K r) (loss r)) η := fam
  refine ⟨r,br,kr.trans bill,blend T f,blend_family z,?_⟩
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
theorem FullDelayed.enlarge (a : FullDelayed T C j b τ δ η)
    (ex : mass T.wt (fun i => B i ∧ ¬C i) ≤ δ') :
    FullDelayed T B j b τ (δ+δ') η := by
  intro K d bd room
  obtain ⟨r,dr,c,f,hf,bad⟩ := a K d bd room
  refine ⟨r,dr,c,f,hf,(mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn bad ex)⟩
  rintro i ⟨on,no⟩
  by_cases hi : C i
  · exact .inl ⟨hi,no⟩
  exact .inr ⟨on,hi⟩

theorem FullDelayed.relax (a : FullDelayed T B j b τ δ η)
    (lo : τ' ≤ τ) (hi : δ ≤ δ') : FullDelayed T B j b τ' δ' η := by
  intro K d bd room
  obtain ⟨r,dr,c,f,hf,bad⟩ := a K d bd room
  exact ⟨r,dr,c,f,hf,(mass_mono T.wt_nn (fun _ i =>
    ⟨i.1,fun ⟨v,hv⟩ => i.2 ⟨v,lo.trans hv⟩⟩)).trans (bad.trans hi)⟩

theorem full_void (no : ∀ i, ¬B i) (nn : 0 ≤ δ) :
    FullDelayed T B j b τ δ η := by
  intro K d bd room
  refine ⟨d,le_rfl,ExplicitCurve.pays_call (H j) K d,fun _ => (0:T.Point → ℝ),
    ⟨fun _ => finiteVec_zero T,fun _ => le_rfl,?_,fun _ => 0,?_,?_⟩,?_⟩
  · simp [sqNorm_zero]
  · simpa using sq_nonneg η
  · intro i a _
    rw [shift_zero,sub_self,rootNorm_zero]
  simpa [mass,emptyAt,no,flag] using nn

end

#print axioms full_collect
end ConcreteF.Windows.Observe
