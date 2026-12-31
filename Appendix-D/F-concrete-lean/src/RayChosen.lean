import RaySequence
import RayInitialEntry
import RayPatternStage

/-!
# Choosing one actual set of tests for both indicated rays

The common level depends on the table and the naming. The arithmetic
bounds, the maximum depth of the amplitudes and the earlier and later
table expansions are specified before that selection.
-/
open scoped Classical
open ExplicitCurve (P E)
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.Windows ConcreteF.RayInitial
open ConcreteF.RayLaw (Law)
open ConcreteF.RayCount (rowControl)
noncomputable section
namespace ConcreteF.RayStage

set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
variable {u n s a b : ℕ} {T : Table Ground} {p : Paint}

structure Space (T : Table Ground) (s a b n : ℕ) : Prop where
  test : T.tests omegaK b
  size : (T.expand omegaK b).card ≤ 2*T.core.card
  early : T.tests omegaK a
  less : (T.expand omegaK a).card ≤ 2*T.core.card
  loaded : s+2*s+12 ≤ a
  enter : s+14 ≤ a
  enough : 2*(s+10)+12+a ≤ b
  rays : s+7 ≤ n

theorem fit {v : ℕ} (lo : 100 ≤ v) : 4*v+40 ≤ P v := by
  have h := WordEst.extra lo
  have k := Nat.mul_le_mul_right v lo
  rw [mul_assoc] at h
  omega

theorem sizes (hu : 256 ≤ u) (core : Core T) (tested : jump 26 u ≤ n) (room : n ≤ actionDepth) :
    Space T (outer u) (P (outer u)) (P (P (outer u))) n := by
  have h := (by decide : 100 ≤ 256).trans (hu.trans (outer_large u))
  have e := fit h
  have l := P.grows (outer u)
  have g := fit (h.trans l)
  have m : P (outer u) ≤ jump 25 u :=
    (P_le_jump 24 _).trans (jump_twice _ _)
  have hi : P (P (outer u)) ≤ n :=
    ((P.mono m).trans ((P_le_jump 25 _).trans (jump_twice _ _))).trans tested
  have mn := P.grows (P (outer u))
  have cap : P (P (outer u)) ≤ actionDepth := hi.trans room
  have includeList (e : ℕ) (le : e ≤ actionDepth) :
      (T.expand omegaK e).card ≤ 2*T.core.card :=
    (Finset.card_le_card (Row.expand_mono T omegaK le)).trans core.expand
  exact ⟨Table.tests_at_most core.tests cap,includeList _ cap,
    Table.tests_at_most core.tests (mn.trans cap),includeList _ (mn.trans cap),
    by omega,by omega,by omega,by omega⟩

theorem Space.base_mass (w : Space T s a b n) (p : Paint) :
    mass (T.W (T.expand omegaK b)) (base T b p (movers (s+6))) ≤ 2 := by
  have h := w.enough
  exact pair_upper T p w.test w.size (RayPattern.cheap_zero omegaK (s+6))
    (RayPattern.cheap_one omegaK (s+6)) (fun _ g => (mem_movers.mp g).2) (by omega)

def Common (T : Table Ground) (s b : ℕ) (p : Paint) (seq : Sequence u) (i : ℕ) : Prop :=
  ∀ L : Law Ground, L.support ⊆ movers (jump 14 (baseSize u i)) →
    rowControl T seq.H (seq.R i) (seq.R (i+1)) L p b (movers (s+6)) 0 1 0 2 (delta u) ∧
    rowControl T seq.H (seq.R i) (seq.R (i+1)) L p b (movers (s+6)) 0 1 1 3 (delta u)

theorem choose (hu : 256 ≤ u) (w : Space T s a b n) (p : Paint) (seq : Sequence u) :
    ∃ i < u^80, Common T s b p seq i :=
  select (T.W_nn _) (w.base_mass p)
    (fun j => binary_unit (along_binary T b p 0 2 j))
    (fun j => binary_unit (along_binary T b p 1 3 j))
    (pow_pos (by omega) _) (show 0 ≤ error u by rw [error_eq]; positivity)
    seq.decrease (pay_error hu)

variable {q : ℝ}

theorem stage (hu : 256 ≤ u) (hq : q/256 = (u:ℝ)⁻¹)
    (w : Space T (outer u) a b n) (p : Paint) :
    ∃ (seq : Sequence u) (i : ℕ), i < u^80 ∧
      Common T (outer u) b p seq i ∧
      Nonempty (RayPattern.Bundle u (baseSize u i) q (seq.R i)) := by
  obtain ⟨seq⟩ := make hu
  obtain ⟨i,hi,c⟩ := choose hu w p seq
  exact ⟨seq,i,hi,c,RayPattern.make_bundle hu hq (base_ge u i) (seq.initial i)⟩

theorem bounded {i : ℕ} (hu : 256 ≤ u) (hi : i < u^80) :
    jump 12 (baseSize u i) ≤ outer u :=
  (jump_order (by decide : 12 ≤ 14) _).trans (level_room hu hi)

#print axioms sizes
#print axioms choose
#print axioms stage
end ConcreteF.RayStage
