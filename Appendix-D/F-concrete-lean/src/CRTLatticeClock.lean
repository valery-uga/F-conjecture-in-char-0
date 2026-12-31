import ResidualSchedule

/-!
# A common size bound for successive list requests and the lattice grid

For input size x a list is requested at every complex place and at each
prime of norm at most x. Its tolerance is x⁻⁶. Permit returned labels
of depth K(E x). At time E(K(E x)) both the length of the list and the
norm of every prime supporting a label are covered. A final step after
each row covers the new reference box. The last twelve steps cover the
enlargement of the prime set, net, generator list and quadrature.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open RationalSections.Localization (placeNorm)
open ConcreteF.CRT ConcreteF.CRT.Lattice
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4300
set_option maxHeartbeats 1400000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

def tick (K : Size) (A i : ℕ) := repeatFn (sandwich K).eval i A
def requestAt (K : Size) (A n r i : ℕ) := tick K A (r*(n+1)+i)
def finishAt (K : Size) (A n R : ℕ) := tick K A (R*(n+1))

variable {A n R r i j x d : ℕ} {K : Size}

theorem tick_initial (K : Size) (A i : ℕ) : A ≤ tick K A i :=
  repeat_size_grows _ _ _

theorem tick_mono (K : Size) (A : ℕ) (h : i ≤ j) : tick K A i ≤ tick K A j :=
  repeat_size _ _ (srefl _) h (Nat.le_refl _)

theorem tick_eq (K : Size) (A i : ℕ) :
    tick K A (i+1) = E (K (E (tick K A i))) := rfl

theorem tick_double (K : Size) (A i : ℕ) : E (E (tick K A i)) ≤ tick K A (i+1) :=
  E.mono (K.grows _)

theorem tick_step (h : x ≤ tick K A i) : E x ≤ tick K A (i+1) :=
  (E.mono (h.trans (E.grows _))).trans (tick_double _ _ _)

theorem tick_successor (ha : primeP ≤ A) (h : x ≤ tick K A i) :
    x + 1 ≤ tick K A (i+1) := by
  have low := primeP_prime.two_le.trans (ha.trans (tick_initial K A i))
  have y := Within.start low h
  have one := Within.start low (Nat.le_trans (by decide : 1 ≤ 2) low)
  exact ((y.add one).pay (Nat.le_trans (by decide) low)).trans (tick_step le_rfl)

theorem tick_grid (K : Size) (ha : primeP ≤ A) (i : ℕ) :
    supportDepth (E (tick K A i)) ≤ tick K A (i+12) := by
  have h : tick K A i ≤ tick K A i := le_rfl
  have net : netDepth (E (E (tick K A i))) ≤ tick K A (i+6) :=
    tick_successor ha (tick_step (tick_step (tick_step (tick_step (tick_step h)))))
  have scale : scaleSize (E (tick K A i)) ≤ tick K A (i+8) :=
    tick_step (tick_step net)
  exact tick_step (tick_step (tick_step (tick_step scale)))

theorem clock_steps (ha : primeP ≤ A) (rr : R ≤ 2*A) (nn : n ≤ 2*A) :
    R*(n+1) + 12 ≤ E A := by
  have high := budget100 ha
  have lo : 2 ≤ A := by omega
  have x := Within.start lo (Nat.le_refl _)
  have twice := (Within.start lo lo).mul x
  have k := twice.weaken nn
  have m := twice.weaken rr
  have one := Within.start lo (by omega : 1 ≤ A)
  have rest := Within.start lo (by omega : 12 ≤ A)
  exact ((m.mul (k.add one)).add rest).pay (by omega)

theorem clock_paid (K : Size) (ha : primeP ≤ A) (rr : R ≤ 2*A) (nn : n ≤ 2*A) :
    supportDepth (E (finishAt K A n R)) ≤ H 0 K A :=
  (tick_grid K ha _).trans (tick_mono K A ((clock_steps ha rr nn).trans (Nat.le_succ _)))

theorem request_initial (K : Size) (A n r i : ℕ) : A ≤ requestAt K A n r i :=
  tick_initial _ _ _

theorem request_mono (K : Size) (A n r : ℕ) (h : i ≤ j) :
    requestAt K A n r i ≤ requestAt K A n r j :=
  tick_mono _ _ (Nat.add_le_add_left h _)

theorem request_eq (K : Size) (A n r i : ℕ) :
    E (K (E (requestAt K A n r i))) = requestAt K A n r (i+1) := rfl

theorem request_next (K : Size) (A n r : ℕ) :
    E (E (requestAt K A n r n)) ≤ requestAt K A n (r+1) 0 := by
  unfold requestAt
  rw [Nat.succ_mul,Nat.add_zero,← Nat.add_assoc]
  exact tick_double _ _ _

theorem request_stop (K : Size) (A n : ℕ) (hr : r < R) :
    requestAt K A n r n ≤ finishAt K A n R := by
  refine tick_mono _ _ (le_trans ?_ (Nat.mul_le_mul_right (n+1) hr))
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.le_succ _) _

theorem finish_large (K : Size) (ha : primeP ≤ A) (hr : 0 < R) (n : ℕ) :
    2*A ≤ finishAt K A n R := by
  have term := Within.start (primeP_prime.two_le.trans ha) (Nat.le_refl _)
  have two := Within.start (primeP_prime.two_le.trans ha) (primeP_prime.two_le.trans ha)
  have base := (two.mul term).pay (primeP_prime.one_lt.le.trans ha)
  have first : A ≤ tick K A 0 := le_rfl
  exact base.trans ((tick_step first).trans (tick_mono _ _ (Nat.mul_pos hr (Nat.succ_pos _))))

theorem short_list_card {L : Finset Groundˣ} (hd : primeP ≤ d)
    (short : ∀ a : ↥L, RatFunc.C a.val.val ∈ opSet omegaK d) : L.card ≤ E d := by
  let f := fun a : Groundˣ => RatFunc.C a.val
  have inj : Function.Injective f := fun _ _ h => Units.ext (RatFunc.C_injective h)
  rw [← Finset.card_image_of_injective L inj]
  refine (Finset.card_le_card ?_).trans (opSet_card_step_E d hd)
  intro y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
  exact short ⟨a,ha⟩

/-- The only conditions required of one list before any later requests. -/
structure ListReply (K : Size) (x : ℕ) (L : Finset Groundˣ) : Prop where
  short : ∀ a : ↥L, RatFunc.C a.val.val ∈ opSet omegaK (K (E x))
  arch : ∀ (a : ↥L) v, placeNorm (.inl v) (a.val.val-1) ≤ ((x:ℝ)^6)⁻¹
  fin : ∀ (a : ↥L) (v : Place), Ideal.absNorm v.asIdeal ≤ x →
    placeNorm (.inr v) (a.val.val-1) ≤ ((x:ℝ)^6)⁻¹

theorem reply_depth (K : Size) (hx : primeP ≤ x) : primeP ≤ K (E x) :=
  hx.trans ((E.grows _).trans (K.grows _))

theorem reply_cap (K : Size) (hx : primeP ≤ x) :
    scalarBound (K (E x)) ≤ E (K (E x)) :=
  (SecondChart.scalarBound_le_P (reply_depth K hx)).trans (Budget.ground_le_E _)

theorem ListReply.card {L : Finset Groundˣ} (h : ListReply K x L) (hx : primeP ≤ x) :
    L.card ≤ E (K (E x)) := short_list_card (reply_depth K hx) h.short

#print axioms clock_paid
#print axioms short_list_card
#print axioms reply_cap
end ConcreteF.TriEnergy.Residual.FixedField
