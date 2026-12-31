import InvariantScaleRate

/-! # A single nonzero parameter contracts all the star-test shifts -/
open scoped Classical
open ExplicitCurve RationalSections
open ConcreteF.CRT ConcreteF.CRT.Lattice ConcreteF.Final
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.JointWindow (inner)
open RationalSections.Localization (placeNorm AllPlaces)
noncomputable section
namespace ConcreteF.Windows.Invariant
set_option maxHeartbeats 1200000
set_option maxRecDepth 4900
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {s c X J : ℕ} {v : ℝ}

def probeDepth (c : ℕ) := E (E (E c)) + 1
def denom (c J : ℕ) := 4 * 2^J * E c

theorem probe_cost (big : primeP ≤ c) (jc : J ≤ c) :
    JointWindow.cost (probeDepth c) J ≤ H 2 ExplicitCurve.identity (E c) := by
  let y := E (E (E c))
  have y0 : c ≤ y := amplitude_grows _
  have high := million (big.trans y0)
  have lo := primeP_prime.two_le.trans (big.trans y0)
  have b := Within.start lo (Nat.le_refl y)
  have one := b.weaken (show 1 ≤ y by omega)
  have three := b.weaken (show 3 ≤ y by omega)
  have price := ((b.add one).add (three.mul (b.weaken (jc.trans y0)))).pay (by omega)
  have paid := five_paid ExplicitCurve.identity (big.trans (E.grows _))
  exact price.trans (((E.grows _).trans (E.grows _)).trans
    (paid.trans (levels_mono (by decide : 0 ≤ 2) _ _)))

theorem precision_price (big : primeP ≤ X) (xc : X ≤ c) (jc : J ≤ c) :
    (scalarBound X + 1) * denom c J ≤ E (E c) := by
  have cap := big.trans (xc.trans (E.grows c))
  have high := million cap
  have lo := primeP_prime.two_le.trans cap
  have b := Within.start lo (Nat.le_refl (E c))
  have one := b.weaken (show 1 ≤ E c by omega)
  have two := b.weaken lo
  have four := b.weaken (show 4 ≤ E c by omega)
  have num := (four.mul (two.pow (b.weaken (jc.trans (E.grows _))))).mul b
  have scal := scalarWithin big (xc.trans (E.grows c))
  exact ((scal.add one).mul num).pay (by omega)

theorem contracting (big : primeP ≤ s) (xc : frameSize s ≤ c)
    (jc : J ≤ c) (width : (E c:ℝ)⁻¹ ≤ v) :
    ∃ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK (probeDepth c) ∧
      window (sites c) 1 r.val ∧
      ∀ z ∈ starScalars s, r.val*z ∈ addWin (sites c) (inner v J) (probeDepth c) := by
  let X := frameSize s
  let d := (scalarBound X+1)*denom c J
  have cp := (frame_big big).trans xc
  have ec := cp.trans (E.grows c)
  have low := (E.grows c).trans (E.grows _)
  have ep := (precision_price (frame_big big) xc jc).trans (P.grows _)
  have dn : 0 < denom c J := by
    have h := primeP_prime.pos.trans_le ec
    unfold denom
    positivity
  have dp : 0 < d := Nat.mul_pos (Nat.succ_pos _) dn
  have card : ({0} : Finset Ground).card ≤ P (E (E c)) := by
    rw [Finset.card_singleton]
    exact primeP_prime.pos.trans_le (cp.trans (low.trans (P.grows _)))
  obtain ⟨r,avoid,small,approx⟩ := weak_step (frame_big big) (xc.trans low) dp ep
    (sites c) (fun u h => ((sites_fin _ _).mp h).trans (low.trans (P.grows _)))
    (fun _ => 0) (by intro _ _; rw [map_zero]; exact opSet_zero _ _) {0} card
  have ne : r ≠ 0 := by simpa using avoid
  have close (w) (hw : w ∈ sites c) : placeNorm w r ≤ (d:ℝ)⁻¹ := by
    simpa only [sub_zero] using (approx w hw).le
  refine ⟨Units.mk0 r ne,opSet_mono _ (Nat.le_succ _) small,?_,?_⟩
  · intro w hw
    exact (close w hw).trans (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr dp))
  intro z hz
  have zs := star_small big z hz
  refine mem_addWin.mpr ⟨?_,?_⟩
  · rw [map_mul]
    exact opSet_mul small (opSet_mono _ ((xc.trans low).trans (E.grows _)) zs)
  intro w hw
  change placeNorm w (r*z) ≤ _
  rw [map_mul]
  have p : placeNorm w r ≤ (((scalarBound X:ℝ)+1)*(denom c J:ℝ))⁻¹ := by
    simpa only [d,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using close w hw
  have q := small_product p (Nat.cast_nonneg _) (Nat.cast_pos.mpr dn)
  refine (mul_le_mul_of_nonneg_left (ground_at (frame_big big) zs w)
    ((placeNorm w).nonneg r)).trans (q.trans ?_)
  rw [denom,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    mul_inv,mul_comm,JointWindow.inner,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right width (by positivity)

#print axioms contracting
#print axioms probe_cost
end ConcreteF.Windows.Invariant
