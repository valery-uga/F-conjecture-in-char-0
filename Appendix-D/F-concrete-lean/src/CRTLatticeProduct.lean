import CRTLatticeBranch
import CRTLatticeTreeCost

/-!
# The product returned by one completed node

The schedule leaves room for the single product of a center element
with a test. Child replies satisfy a stronger tolerance than needed by
the parent, including at places first introduced by its own window.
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
set_option maxHeartbeats 1400000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {t : ℝ} {x y d e : ℕ} {K : Size}
    {T : Reply Groundˣ} {b : Calls t → Reply Groundˣ} {Z : Finset Groundˣ}

theorem room_product (K : Size) (big : primeP ≤ y) (tol : t⁻¹ ≤ y)
    (r i : Slot t) :
    K (E (requestAt K y (callCount t) r.val i.val)) + 1 ≤ H 0 K y := by
  let z := requestAt K y (callCount t) r.val i.val
  have high := reply_depth K (big.trans (request_initial K y (callCount t) r.val i.val))
  have lo := primeP_prime.two_le.trans high
  have step : K (E z) + 1 ≤ E (K (E z)) :=
    ((Within.start lo (Nat.le_refl _)).add (Within.start lo
      (Nat.le_trans (by decide : 1 ≤ 2) lo))).pay (Nat.le_trans (by decide) lo)
  have stop : requestAt K y (callCount t) r.val (i.val+1) ≤ standardEnd K y t :=
    (request_mono _ _ _ _ i.isLt).trans (request_stop _ _ _ r.isLt)
  exact step.trans ((request_eq K y (callCount t) r.val i.val).trans_le
    (stop.trans ((E.grows _).trans ((support_grows _).trans (standard_price K big tol)))))

theorem room_center (K : Size) (big : primeP ≤ x) (start : E x ≤ y) :
    K (E x) + 1 ≤ H 0 K y := by
  have bound : K (E x) ≤ K (E y) := K.mono (start.trans (E.grows _))
  have lo := primeP_prime.two_le.trans ((reply_depth K big).trans bound)
  have step : K (E x) + 1 ≤ E (K (E y)) :=
    ((Within.start lo bound).add (Within.start lo
      (Nat.le_trans (by decide : 1 ≤ 2) lo))).pay (Nat.le_trans (by decide) lo)
  exact step.trans (tick_mono K y (Nat.le_trans (by decide : 1 ≤ 2) (two_le_count _)))

private theorem near_product (p : AbsoluteValue Ground ℝ) {a b : Ground} (big : primeP ≤ x)
    (ha : p (a-1) ≤ ((x:ℝ)^6)⁻¹/10) (hb : p (b-1) ≤ ((x:ℝ)^6)⁻¹/10) :
    p (a*b-1) ≤ ((x:ℝ)^6)⁻¹ := by
  have le : ((x:ℝ)^6)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [budget_real big]))
  have bound : p b ≤ 2 := by
    have h := p.add_le (b-1) 1
    rw [sub_add_cancel,map_one] at h
    linarith only [h,hb,le]
  rw [show a*b-1 = (a-1)*b+(b-1) by ring]
  refine (p.add_le _ _).trans ?_
  rw [map_mul]
  refine (add_le_add (mul_le_mul ha bound (p.nonneg _) ((p.nonneg _).trans ha)) hb).trans ?_
  linarith only [p.nonneg (a-1),ha]

theorem branch_tests (center : Extra x d T.set)
    (children : ∀ i, Extra x d (b i).set) (tests : Extra x d Z) :
    Extra x d (branch T b Z).tests := by
  have cover (a : ↥(branch T b Z).tests) : ∃ L : Finset Groundˣ, a.val ∈ L ∧ Extra x d L := by
    rcases Finset.mem_union.mp a.property with left|right
    · rcases Finset.mem_union.mp left with hz|ht
      · exact ⟨Z,hz,tests⟩
      exact ⟨T.set,ht,center⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp right
    exact ⟨_,hi,children i⟩
  choose M mem good using cover
  exact ⟨fun a => (good a).short ⟨a.val,mem a⟩, fun a => (good a).arch ⟨a.val,mem a⟩,
    fun a => (good a).fin ⟨a.val,mem a⟩⟩

local instance (priority := 2000) unitsDecEq : DecidableEq Groundˣ :=
  fun a b => Classical.propDecidable (a = b)

theorem product_window {o : Branch t} (big : primeP ≤ x) (center : Extra x d o.center)
    (test : Extra x d o.tests) : Legal x (d+1) o.output := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hz
    change RatFunc.C ((a*b).val) ∈ _
    rw [Units.val_mul,map_mul]
    exact opSet_mul (test.short ⟨_,ha⟩) (center.short ⟨_,hb⟩)
  · rintro ⟨z,hz⟩ v
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hz
    exact near_product _ big (test.arch ⟨_,ha⟩ v) (center.arch ⟨_,hb⟩ v)
  rintro ⟨z,hz⟩ v hv
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hz
  exact near_product _ big (test.fin ⟨_,ha⟩ v hv) (center.fin ⟨_,hb⟩ v hv)

theorem branch_done (big : primeP ≤ x) (tol : t⁻¹ ≤ x) (start : E x ≤ y)
    (paid : H 0 K y ≤ e) (center : Legal (E x) (K (E x)) T.set)
    (req : ∀ r i, ListReply K (requestAt K y (callCount t) r.val i.val) (b (r,i)).set)
    (tests : Extra x (e-1) Z) : Legal x e (branch T b Z).output := by
  have le := (E.grows x).trans start
  have cap := (room_center K big start).trans paid
  have cen : Extra x (e-1) T.set := center.extra big le_rfl (by omega)
  have child (j : Calls t) : Extra x (e-1) (b j).set := by
    obtain ⟨r,i⟩ := j
    have high := (room_product K (big.trans le) (tol.trans (Nat.cast_le.mpr le)) r i).trans paid
    exact (req r i).extra big (start.trans (request_initial _ _ _ _ _)) (by omega)
  have win := product_window (o := branch T b Z) big cen (branch_tests cen child tests)
  exact win.mono le_rfl (by omega) le_rfl

#print axioms branch_tests
#print axioms branch_done
end ConcreteF.TriEnergy.Residual.FixedField
