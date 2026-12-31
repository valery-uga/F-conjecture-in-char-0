import ArchSample

/-! # An inverse integer suffices for a single archimedean place. -/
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



open NumberField (InfinitePlace)
variable {ν : InfinitePlace Ground}
def samplerDenom (c s J : ℕ) := (scalarBound (frameSize s)+1)*denom c J

theorem arch_contracting (ν : InfinitePlace Ground) (big : primeP ≤ s) (xc : frameSize s ≤ c)
    (jc : J ≤ c) (width : (E c:ℝ)⁻¹ ≤ v) :
    ∃ r : Groundˣ, r.val = (samplerDenom c s J : Ground)⁻¹ ∧ RatFunc.C r.val ∈ opSet omegaK (probeDepth c) ∧
      window {Sum.inl ν} 1 r.val ∧
      ∀ z ∈ starScalars s, r.val*z ∈ addWin {Sum.inl ν} (inner v J) (probeDepth c) := by
  let X := frameSize s
  let d := (scalarBound X+1)*denom c J
  have cp := (frame_big big).trans xc
  have ec := cp.trans (E.grows c)
  have low := (E.grows c).trans (E.grows _)
  have dn : 0 < denom c J := by
    have h := primeP_prime.pos.trans_le ec
    unfold denom
    positivity
  have dp : 0 < d := Nat.mul_pos (Nat.succ_pos _) dn
  let r : Ground := (d:Ground)⁻¹
  have ne : r ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr dp.ne')
  have small : RatFunc.C r ∈ opSet omegaK (E (E (E c))) := by
    rw [show r = (d:Ground)⁻¹ from rfl,map_inv₀,map_natCast]
    have price : d+1 ≤ E (E (E c)) := (Nat.add_le_add (precision_price (frame_big big) xc jc)
      (by decide : 1 ≤ 4)).trans (Observe.width_cost (ec.trans (E.grows _))).2.2
    exact opSet_mono _ price (opSet_inv (nat_depth _ d))
  have close (w) (hw : w ∈ ({Sum.inl ν} : Finset (AllPlaces Ground))) : placeNorm w r ≤ (d:ℝ)⁻¹ := by
    rw [Finset.mem_singleton.mp hw,show r = (d:Ground)⁻¹ from rfl,map_inv₀]
    exact (congrArg Inv.inv (InfinitePlace.map_natCast ν d)).le
  refine ⟨Units.mk0 r ne,rfl,opSet_mono _ (Nat.le_succ _) small,?_,?_⟩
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

#print axioms arch_contracting
end ConcreteF.Windows.Invariant
