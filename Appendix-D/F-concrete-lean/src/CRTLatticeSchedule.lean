import CRTLatticeClock

/-!
# The explicit schedule from the single-list response condition

The call table may use a different child for each request. Its arguments
are the round and the position within that round. Every radius and place
cutoff is fixed in advance by the cost function K, the seed A and these
two indices.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4600
set_option maxHeartbeats 1900000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {J : Type} {o : Offer Groundˣ J} {A n R r i j x y : ℕ} {t : ℝ}

theorem request_earlier (K : Size) (big : primeP ≤ A) (n r : ℕ) (h : j < i) :
    scalarBound (K (E (requestAt K A n r j))) ≤ requestAt K A n r i :=
  (reply_cap K (big.trans (request_initial K A n r j))).trans
    ((request_eq K A n r j).trans_le (request_mono K A n r h))

theorem request_precision (big : primeP ≤ x) (inc : x ≤ y) :
    ((y:ℝ)^6)⁻¹ ≤ ((x:ℝ)^6)⁻¹ :=
  inv_anti₀ (pow_pos (budget_pos big) _) (pow_le_pow_left₀
    (Nat.cast_nonneg _) (Nat.cast_le.mpr inc) _)

def scheduleOfCalls (K : Size)
    (big : primeP ≤ A) (pos : 0 < t) (small : t ≤ 1) (tol : t⁻¹ ≤ A)
    (enough : 1 < (R:ℝ)*t) (count : 2 ≤ (n:ℝ)*t) (rr : R ≤ 2*A) (nn : n ≤ 2*A)
    (call : Fin R → Fin n → J)
    (req : ∀ r i, ListReply K (requestAt K A n r.val i.val) (o.lists (call r i))) :
    Schedule (Fin n) o t A (finishAt K A n R) := by
  have hr : 0 < R := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at enough
    exact not_lt_of_ge zero_le_one enough
  have pre (r : Fin R) (i : ℕ) := big.trans (request_initial K A n r.val i)
  have radius (r : Fin R) (i : Fin n) := request_precision (pre r 0)
    (request_mono K A n r.val (Nat.zero_le i.val))
  refine {
    rounds := R
    enough := enough
    count := by rw [Fintype.card_fin]; exact count
    big := big
    inc := tick_initial _ _ _
    pos := pos
    small := small
    tol := tol
    span := rr.trans (finish_large K big hr n)
    slots := by rw [Fintype.card_fin]; exact nn.trans (finish_large K big hr n)
    call := call
    before := fun r => requestAt K A n r.val 0
    after := fun r => requestAt K A n r.val n
    start := fun _ => request_initial _ _ _ _ _
    grow := fun _ => request_mono _ _ _ _ (Nat.zero_le _)
    stop := fun r => request_stop _ _ _ r.isLt
    next := ?_
    depth := fun r i => K (E (requestAt K A n r.val i.val))
    wide := fun r i => reply_depth _ (pre r i.val)
    bound := fun r i => request_earlier _ big _ _ i.isLt
    short := fun r i => (req r i).short
    length := fun r i => ((req r i).card (pre r i.val)).trans
      ((request_eq K A n r.val i.val).trans_le (request_mono _ _ _ _ i.isLt))
    arch := fun r i a v => ((req r i).arch a v).trans (radius r i)
    fin := ?_
  }
  · intro r s eq
    rw [eq]
    exact request_next _ _ _ _
  intro r i a v hv
  refine ((req r i).fin a v ?_).trans (radius r i)
  rcases hv with old | ⟨j,lt,fresh⟩
  · exact old.trans (request_mono _ _ _ _ (Nat.zero_le _))
  exact fresh.trans (request_earlier K big n r.val lt)

def callCount (t : ℝ) : ℕ := 2 * ⌈t⁻¹⌉₊

theorem callCount_le (tol : t⁻¹ ≤ A) : callCount t ≤ 2*A :=
  Nat.mul_le_mul_left _ (Nat.ceil_le.mpr tol)

theorem callCount_enough (pos : 0 < t) : 2 ≤ (callCount t:ℝ)*t := by
  rw [callCount,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact le_mul_of_one_le_right (by norm_num)
    (by rw [← div_le_iff₀ pos,one_div]; exact Nat.le_ceil _)

theorem callCount_pos (pos : 0 < t) : 0 < callCount t :=
  Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (inv_pos.mpr pos))

abbrev Slot (t : ℝ) := Fin (callCount t)

theorem slot_nonempty (pos : 0 < t) : Nonempty (Slot t) := ⟨⟨0,callCount_pos pos⟩⟩

def standardEnd (K : Size) (A : ℕ) (t : ℝ) := finishAt K A (callCount t) (callCount t)

theorem standard_price (K : Size) (big : primeP ≤ A) (tol : t⁻¹ ≤ A) :
    supportDepth (E (standardEnd K A t)) ≤ H 0 K A :=
  clock_paid K big (callCount_le tol) (callCount_le tol)

def standardSchedule (K : Size)
    (big : primeP ≤ A) (pos : 0 < t) (small : t ≤ 1) (tol : t⁻¹ ≤ A)
    (call : Slot t → Slot t → J)
    (req : ∀ r i, ListReply K (requestAt K A (callCount t) r.val i.val) (o.lists (call r i))) :
    Schedule (Slot t) o t A (standardEnd K A t) :=
  scheduleOfCalls K big pos small tol (one_lt_two.trans_le (callCount_enough pos))
    (callCount_enough pos) (callCount_le tol) (callCount_le tol) call req

#print axioms request_earlier
#print axioms scheduleOfCalls
#print axioms standardSchedule
#print axioms standard_price
end ConcreteF.TriEnergy.Residual.FixedField
