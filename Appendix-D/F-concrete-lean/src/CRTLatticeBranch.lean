import CRTLatticeSchedule
import VecTreeBuild

/-!
# One node of the tree of arithmetic requests

The zero child supplies the common center. Each remaining child is
indexed by a round and slot of the schedule. All replies are available
before the parent specifies its additional tests. Every returned word
is a product of one test and one member of the center.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open RationalSections.Localization (placeNorm)
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4500
set_option maxHeartbeats 1500000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

abbrev Calls (t : ℝ) := Slot t × Slot t
abbrev Branch (t : ℝ) := Offer Groundˣ (Calls t)
abbrev Bundle (t : ℝ) (n : ℕ) := Tree.Packet Groundˣ (Calls t) ℕ n

structure Allowed (x d : ℕ) (L : Finset Groundˣ) (ε : ℝ) : Prop where
  short : ∀ a : ↥L, RatFunc.C a.val.val ∈ opSet omegaK d
  arch : ∀ (a : ↥L) v, placeNorm (.inl v) (a.val.val-1) ≤ ε
  fin : ∀ (a : ↥L) (v : Place), Ideal.absNorm v.asIdeal ≤ x →
    placeNorm (.inr v) (a.val.val-1) ≤ ε

abbrev Legal (x d : ℕ) (L : Finset Groundˣ) := Allowed x d L (((x:ℝ)^6)⁻¹)
abbrev Extra (x d : ℕ) (L : Finset Groundˣ) := Allowed x d L (((x:ℝ)^6)⁻¹/10)

variable {t : ℝ} {x y d e A D : ℕ} {K : Size} {L L' : Finset Groundˣ}

def branch (T : Reply Groundˣ) (b : Calls t → Reply Groundˣ) (Z : Finset Groundˣ) :
    Branch t where
  center := T.set
  lists i := (b i).set
  tests := (Z ∪ T.set) ∪ Finset.univ.biUnion (fun i => (b i).set)
  hasOne := T.one
  listOne i := (b i).one
  center_test _ h := Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr h)))
  list_test i _ h := Finset.mem_union.mpr
    (.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩))

/-- The arithmetic input for each node may depend on its center, and
its list of auxiliary tests may further depend on all replies. -/
structure Rule (t : ℝ) (D A : ℕ) (K : ℕ → Size) (P : ℕ → Branch t → Prop) : Prop where
  big : primeP ≤ A
  tol : t⁻¹ ≤ A
  center : ∀ h < D, ∀ x, A ≤ x → K h (E x) ≤ K (h+1) x
  step : ∀ h < D, ∀ x, A ≤ x → K (h+1) x ≤ K D A →
    ∀ T : Reply Groundˣ, Legal (E x) (K h (E x)) T.set →
    ∃ y : ℕ, E x ≤ y ∧ H 0 (K h) y ≤ K (h+1) x ∧
      ∀ b : Calls t → Reply Groundˣ,
      (∀ r i, ListReply (K h) (requestAt (K h) y (callCount t) r.val i.val) (b (r,i)).set) →
      ∃ Z, Extra x (K (h+1) x - 1) Z ∧ P x (branch T b Z)

structure Correct (P : ℕ → Branch t → Prop) (A x d : ℕ) {n : ℕ} (p : Bundle t n) : Prop where
  tree : Reaches p.offers n p.result.set
  result : Legal x d p.result.set
  state : ∀ i, A ≤ p.states i
  spec : ∀ i, P (p.states i) (p.offers i)

theorem branch_extra (T : Reply Groundˣ) (b : Calls t → Reply Groundˣ) (Z : Finset Groundˣ) :
    Z ⊆ (branch T b Z).tests :=
  fun _ hz => Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hz)))

def branchSchedule (K : Size) (big : primeP ≤ A) (pos : 0 < t) (small : t ≤ 1)
    (tol : t⁻¹ ≤ A) (T : Reply Groundˣ) (b : Calls t → Reply Groundˣ)
    (req : ∀ r i, ListReply K (requestAt K A (callCount t) r.val i.val) (b (r,i)).set)
    (Z : Finset Groundˣ) :
    Schedule (Slot t) (branch T b Z) t A (standardEnd K A t) :=
  standardSchedule K big pos small tol (fun r i => (r,i)) req

theorem Allowed.one (x d : ℕ) : Legal x d {1} := by
  constructor
  · rintro ⟨a,ha⟩
    obtain rfl := Finset.mem_singleton.mp ha
    simp only [Units.val_one,map_one]
    exact opSet_one _ _
  · rintro ⟨a,ha⟩ v
    obtain rfl := Finset.mem_singleton.mp ha
    simp only [Units.val_one,sub_self,map_zero]
    positivity
  rintro ⟨a,ha⟩ v _
  obtain rfl := Finset.mem_singleton.mp ha
  simp only [Units.val_one,sub_self,map_zero]
  positivity

theorem Allowed.mono {ε δ : ℝ} (h : Allowed y d L ε)
    (places : x ≤ y) (step : d ≤ e) (tol : ε ≤ δ) : Allowed x e L δ :=
  ⟨fun a => opSet_mono _ step (h.short a),fun a v => (h.arch a v).trans tol,
    fun a v hv => (h.fin a v (hv.trans places)).trans tol⟩

theorem window_tenth (big : primeP ≤ x) :
    ((E x:ℝ)^6)⁻¹ ≤ ((x:ℝ)^6)⁻¹/10 := by
  have lo := budget100 big
  have min : 2 ≤ x := by omega
  have ten := Within.start min (show 10 ≤ x by omega)
  have bound : (10:ℝ)*x ≤ E x := by
    exact_mod_cast (ten.mul (Within.start min (Nat.le_refl _))).pay (by omega)
  have positive := budget_pos big
  have factor : (x:ℝ)^6 * 10 ≤ (E x:ℝ)^6 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) bound 6)
    rw [mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [div_eq_mul_inv,← mul_inv]
  exact inv_anti₀ (by positivity) factor

theorem Allowed.reply (h : Legal (E x) (K (E x)) L) (big : primeP ≤ x) :
    ListReply K x L := by
  have u := h.mono (E.grows x) le_rfl (request_precision big (E.grows x))
  exact ⟨u.short,u.arch,u.fin⟩

theorem Allowed.extra (h : Legal y d L) (big : primeP ≤ x) (places : E x ≤ y)
    (step : d ≤ e) : Extra x e L :=
  h.mono ((E.grows _).trans places) step
    ((request_precision (big.trans (E.grows _)) places).trans (window_tenth big))

theorem ListReply.extra (h : ListReply K y L) (big : primeP ≤ x) (places : E x ≤ y)
    (step : K (E y) ≤ e) : Extra x e L :=
  Allowed.extra (show Legal y (K (E y)) L from ⟨h.short,h.arch,h.fin⟩) big places step

#print axioms branchSchedule
#print axioms window_tenth
end ConcreteF.TriEnergy.Residual.FixedField
