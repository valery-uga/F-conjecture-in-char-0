import ObliqueSix

/-!
# A base window at one new pole of the common sample

The four original labels on kX and two new labels at c are sufficient.
The output level depends only on t, so it precedes the scalar sample.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.Windows
open ConcreteF.ObliqueQuartet (n n_conj small_n)
open ConcreteF.Pencil (frame frame_mass frame_drift frame_size frame_tests)
open ConcreteF.JointWindow (UnitVector Near)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open RatFunc (C)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Oblique
set_option maxHeartbeats 1300000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {m : Posn Ground} {c d e r : Ground} {u t : ℕ} {α η : ℝ}

theorem new_cost (big : primeP ≤ u) :
    jump 28 (u+(u+2)+4) + 3*(u+(u+2)+4) + 16 ≤ jump 32 u := by
  let v := u+(u+2)+4
  have h := Regular.p100 big
  have lo : v ≤ jump 0 u := (show v ≤ 4*u+40 by unfold v; omega).trans
    ((RayStage.fit h).trans (P_le_jump _ _))
  have lim := ((jump 28).mono lo).trans
    (jump_comp (by decide : 28 < 30) (by decide : 0 < 30))
  have l : v ≤ jump 30 u := ((jump 28).grows v).trans lim
  have p := RayStage.fit (h.trans ((jump 30).grows u))
  change jump 28 v + 3*v + 16 ≤ _
  exact (show _ ≤ 4*jump 30 u+40 by omega).trans
    (p.trans ((P_le_jump _ _).trans (jump_comp (by decide : 0 < 32) (by decide))))

theorem transport (m : Posn Ground) (c : Ground) (r : Groundˣ) :
    (m*n c)*rowOp (-c) 0 r = act m c r*(m*n c) := by
  rw [act,mul_inv_rev]
  have h := (mul_inv_eq_iff_eq_mul.mp (n_conj c r))
  rw [mul_assoc m (n c),h]
  group

theorem new_pole (core : Core T) (big : primeP ≤ t) (tu : t ≤ u)
    (la : (t:ℝ)⁻¹ ≤ α) (ha : α ≤ 1) (le : (u:ℝ)⁻¹ ≤ η) (he : η ≤ 1)
    (hm : small omegaK u m) (hc : C c ∈ opSet omegaK u) (hr : C r ∈ opSet omegaK u)
    (hd : C d ∈ opSet omegaK u) (he' : C e ∈ opSet omegaK u)
    (ne : r ≠ 1) (paid : jump 32 u ≤ actionDepth) (p : Paint) :
    ∃ y, u ≤ y ∧ y ≤ jump 32 u ∧ ∃ g : T.Point → ℝ, UnitVector T g ∧
      Near T g (act m c) (sites y) (y:ℝ)⁻¹ (jump 20 y) η ∧
      mass T.wt (fun i => six (p.val ∘ T.colors i ∘ m) d e c r ∧
        g (row T T.core i) < (E t:ℝ)⁻¹) ≤ α := by
  let v := u+(u+2)+4
  have uv : u ≤ v := by unfold v; omega
  have hv := big.trans tu
  have small := hm.mul (small_n hc)
  have price := new_cost hv
  have pr := price.trans paid
  have co (i) := (vertices hc hr hd he' i).mono (by unfold v; omega : u+2 ≤ v)
  have axis : SecondChart.Bdd omegaK (v+4) (0,-c) := by
    constructor
    · change C (0:Ground) ∈ _
      rw [map_zero]; exact opSet_zero _ _
    change C (-c) ∈ _
    rw [map_neg]
    exact opSet_mono _ (by omega) (opSet_neg hc)
  obtain ⟨y,lo,up,g,hg,move,cover⟩ := fixed_line big (tu.trans uv) la ha
    ((WordEst.inv_mono (Regular.p100 hv) uv).trans le) he co axis
    (frame_tests small pr core.tests) (frame_size small pr core.expand)
  have room : jump 28 v ≤ jump 32 u :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ 16).trans price)
  refine ⟨y,uv.trans lo,((jump 20).grows y).trans (up.trans room),
    shift T (m*n c) g,FrameSide.push hg,?_,?_⟩
  · intro a ha
    rw [frame_drift T (m*n c) g (transport m c a)]
    exact move a ha
  rw [←frame_mass T (m*n c)] at cover
  exact (mass_mono T.wt_nn (fun _ h => ⟨present ne h.1,h.2⟩)).trans cover

#print axioms new_pole
end ConcreteF.Oblique
