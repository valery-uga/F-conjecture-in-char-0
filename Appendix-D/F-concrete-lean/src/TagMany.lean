import TagMix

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

def Supply (T : Table Ground) (B : T.Active → Prop) (h : RatFunc Ground) (r n : ℕ) (τ δ η : ℝ) :=
  ∃ f : ↥(sites r) → T.Point → ℝ, placed T h r n r η f ∧ mass T.wt (emptyAt T B f τ) ≤ δ

theorem Supply.later (a : Supply T B h r n τ δ η) (big : primeP ≤ r) (le : r ≤ s) (dn : d ≤ n) :
    Supply T B h s d τ δ η := by
  obtain ⟨f,hf,exc⟩ := a
  exact ⟨_,hf.lift le (primeP_prime.pos.trans_le big) le dn,
    pad_cover le (fun _ z => z) le_rfl exc⟩

def Bill (j : ℕ) (K : Size) (l : ℕ) := repeatFn (H j).run l K

def Delayed (T : Table Ground) (B : T.Active → Prop) (h : RatFunc Ground)
    (j x : ℕ) (τ δ η : ℝ) :=
  ∀ (K : Size) (b : ℕ), x ≤ b → H j K b ≤ actionDepth →
    ∃ r, b ≤ r ∧ K r ≤ H j K b ∧ Supply T B h r (K r) τ δ η

variable {A : I → T.Active → Prop}

theorem one_list (all : ∀ i, Delayed T (A i) h j x τ δ η)
    (K : Size) (big : primeP ≤ x) (l : List I) (le : x ≤ b)
    (room : Bill j K l.length b ≤ actionDepth) :
    ∃ r, b ≤ r ∧ K r ≤ Bill j K l.length b ∧ ∀ i ∈ l, Supply T (A i) h r (K r) τ δ η := by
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

theorem collect [Fintype I] [Nonempty I] (all : ∀ i, Delayed T (A i) h j x τ δ η)
    (big : primeP ≤ x) (many : Fintype.card I ≤ count x)
    (hit : ∀ i, 0 < T.wt i → B i → ∃ k, A k i) :
    Delayed T B h (j+1) x (τ/(Fintype.card I:ℝ)) ((Fintype.card I:ℝ)*δ) η := by
  intro K b le room
  let l := (Finset.univ : Finset I).toList
  have bound : l.length ≤ count b := by simpa [l] using many.trans (ExplicitCurve.count_mono le)
  have bill : Bill j K l.length b ≤ H (j+1) K b :=
    ExplicitCurve.repeat_level (H j) (ExplicitCurve.srefl K) bound b
  obtain ⟨r,br,kr,supply⟩ := one_list all K big l le (bill.trans room)
  choose f fam cov using fun i => supply i (by simp [l])
  have z : ∀ i, Positive.Family T (f i) (Positive.singles (Row.motion h) (sites r) (K r) r) η := fam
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

#print axioms collect
end ConcreteF.Windows.Regular
