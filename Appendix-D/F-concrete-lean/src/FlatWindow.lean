import FlatFrame

/-!
# A translation witness at a disputed oblique side

The mass error is at most 2^(-50) on the entire event, including
all choices of the endpoint copies. The output coefficients and
the input size are identical for the two sides.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.JointWindow (Across UnitVector)
open ExplicitCurve (H E P count)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

namespace Support
theorem tight {D c : ℕ} (big : primeP ≤ D) (cap : D ≤ jump 10003 c) :
    (Fintype.card (Two.Index D):ℝ)*(6*precision c) ≤ Child.loss := by
  have h := card_low big cap
  let y := jump 10005 c
  have l : primeP ≤ y := big.trans (cap.trans (jump_order (by decide) _))
  have a := Regular.p100 l
  have b : 6 ≤ y := by omega
  have p : (Fintype.card (Two.Index D)*6)*y ≤ jump 10006 c := by
    apply le_trans _ ((P_le_jump 10005 _).trans (jump_twice 10005 c))
    have f : Fintype.card (Two.Index D)*6 ≤ 10*y := by change _ ≤ y at h; omega
    exact (Nat.mul_le_mul_right _ f).trans (WordEst.extra a)
  have cut : ((Fintype.card (Two.Index D):ℝ)*6)*y ≤ jump 10006 c := by exact_mod_cast p
  have hp : (0:ℝ) < y := Nat.cast_pos.mpr (by omega)
  have lp : y ≤ jump 10006 c := jump_order (by decide) _
  have pp : (0:ℝ) < jump 10006 c := hp.trans_le (Nat.cast_le.mpr lp)
  have hand : (Fintype.card (Two.Index D):ℝ)*(6*precision c) ≤ (y:ℝ)⁻¹ := by
    rw [precision,← mul_assoc,←div_eq_mul_inv,←one_div,div_le_div_iff₀ pp hp,one_mul]
    exact cut
  exact hand.trans (Child.loss_low l)

end Support

namespace FrameSide
def budget (u : ℕ) := jump 50002 u
def limit (u : ℕ) := jump 50003 u
def early (u : ℕ) := jump 10008 u

theorem bank (u : ℕ) : H 8 (jump 50000) (Support.pay u) ≤ budget u :=
  (Support.higher (by decide : 8 ≤ 50000) _).trans
    (jump_comp (by decide : 50001 < 50002) (by decide : 40000 < 50002))

theorem fits {u : ℕ} (big : primeP ≤ u) :
    u+u+6+5 ≤ Support.pay u ∧ u+u+budget u+17 ≤ limit u := by
  have a := Regular.p100 big
  have b : u ≤ budget u := (jump 50002).grows u
  exact ⟨(show u+u+6+5 ≤ 4*u+40 by omega).trans ((RayStage.fit a).trans (P_le_jump _ _)),
    (show u+u+budget u+17 ≤ 4*budget u+40 by omega).trans
      ((RayStage.fit (a.trans b)).trans ((P_le_jump 50002 _).trans (jump_twice _ _)))⟩

variable {T : Table Ground} {u : ℕ} {m : Posn Ground} {x y z : RatFunc Ground}

structure Window (T : Table Ground) (m : Posn Ground) (x y z : RatFunc Ground) (u : ℕ) where
  r : ℕ
  lower : Support.pay u ≤ r
  price : jump 50000 r ≤ budget u
  f : T.Point → ℝ
  unit : UnitVector T f
  translate : Across T f (Row.motion (m z-m y)) (sites r) (r:ℝ)⁻¹ (jump 50000 r) (Support.drift u)
  large : mass T.wt (fun i => event T m x y z u (limit u) i ∧
    f (row T T.core i) < Support.level u) ≤ Child.loss

theorem get (core : Core T) (big : primeP ≤ u) (paid : budget u ≤ actionDepth)
    (hm : small omegaK u m) (mx : x ∈ plane u) (my : y ∈ plane u) (mz : z ∈ plane u)
    (off : ¬runs y (z-y) x) : Nonempty (Window T m x y z u) := by
  have cap : u ≤ jump 10003 u := (jump 10003).grows _
  have scale := big.trans ((jump 10006).grows u)
  have low : primeP ≤ Support.pay u := big.trans ((jump 40000).grows _)
  have q0 : (Support.pay u:ℝ)⁻¹ ≤ Support.precision u :=
    WordEst.inv_mono (Regular.p100 scale) (jump_order (by decide) _)
  have q1 : Support.precision u ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le scale)
  have q2 : Support.drift u ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le low)
  have card : Fintype.card (Two.Index u) ≤ count (Support.pay u) :=
    ((Support.card_low big cap).trans (jump_order (by decide : 10005 ≤ 40000) _)).trans
      ((Nat.le_succ _).trans (ExplicitCurve.count_ge _))
  let _ := Support.populated u
  have call := named (T:=T) hm mx my mz off (fits big).2
  obtain ⟨r,ar,kr,f,unit,joint,cover⟩ := Confine.collective (jump 50000) call
    (F:=event T m x y z u (limit u)) (fun _ _ => pick)
    (big.trans (by omega)) (fits big).1 q0 q1 (le_refl (Support.drift u)) q2 card
    core.tests core.expand (bank u) paid
  have short {v} (hv : v ∈ plane u) := image_depth hm (Finset.mem_image_of_mem m hv)
  refine ⟨⟨r,ar,kr.trans (bank u),f,unit,(joint _ (short my) (base_runs _ _)).2
    _ (short mz) (last_runs _ _),?_⟩⟩
  exact (mass_mono T.wt_nn (fun _ h => ⟨h.1,h.2.trans_le (Support.low_level big cap)⟩)).trans
    (cover.trans (Support.tight big cap))

#print axioms get
end FrameSide
end ConcreteF.Windows
