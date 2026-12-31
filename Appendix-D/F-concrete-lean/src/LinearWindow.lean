import LinearFull

/-!
# An additive window on any one regular frame

After transforming the chart, the translation direction is m(1)-m(0).
The covered level depends on the original accuracy, independently of
the window and the requested motion accuracy.
-/
open scoped Classical
open ExplicitCurve (H E P Size)
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.Windows
open ConcreteF.Pencil (frame frame_mass frame_size frame_tests frame_drift)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def Window (T : Table Ground) (u : ℕ) (m : Posn Ground) (r d : ℕ) (α η : ℝ) :=
  ∃ f : T.Point → ℝ, UnitVector T f ∧
    Across T f (Row.motion (m 1-m 0)) (sites r) (r:ℝ)⁻¹ d η ∧
    mass T.wt (fun i => Cert (plane u) (T.colors i ∘ m) ∧
      f (row T T.core i) < Child.initial u) ≤ α

variable {T : Table Ground} {m : Posn Ground} {u v b d r n : ℕ} {α η : ℝ}

theorem pay (K : Size) (big : primeP ≤ u) (le : u ≤ b) :
    H 6 K (E b) + 3*u + 16 ≤ H 8 K b := by
  have h : H 6 K (E b) ≤ H 7 K b := ((H 6 K).mono (Pencil.E_size K 6 b)).trans (Pencil.twice_size K 6 b)
  have l := le.trans ((H 7 K).grows b)
  have e := RayStage.fit ((Regular.p100 big).trans l)
  exact (show _ ≤ 4*H 7 K b+40 by omega).trans (e.trans
    ((Budget.ground_le_E _).trans ((Pencil.E_size K 7 _).trans (Pencil.twice_size _ _ _))))

theorem Window.later (w : Window T u m r d α η) (big : primeP ≤ r)
    (rv : r ≤ v) (nd : n ≤ d) : Window T u m v n α η := by
  obtain ⟨f,hf,dr,cov⟩ := w
  exact ⟨f,hf,dr.weaken (sites_mono rv) (WordEst.inv_mono (Regular.p100 big) rv) nd le_rfl,cov⟩

theorem window (core : Core T) (big : primeP ≤ u) (le : u ≤ b)
    (hm : small omegaK u m) (K : Size) (la : loss u ≤ α) (ha : α ≤ 1)
    (el : loss b ≤ η) (he : η ≤ 1) (room : H 8 K b ≤ actionDepth) :
    ∃ r, b ≤ r ∧ K r ≤ H 8 K b ∧ Window T u m r (K r) α η := by
  have h := big.trans le
  have dr := (Regular.Rate.small h el).grow (by decide : 0 ≤ 1)
  have cost := pay K big le
  have q := Regular.full_payment big le ((WordEst.inv_mono (Regular.p100 big) le).trans la) ha dr he
  have fit := cost.trans room
  obtain ⟨c,ac,kc,g,hg,joint,cover⟩ :=
    Pencil.prepared K q (frame_tests hm fit core.tests) (frame_size hm fit core.expand) le_rfl
  have axes := (TriEnergy.Pencil.axes joint).1
  have price := Pencil.width_paid q.range.degree (q.range.input.trans ac)
    (q.first.trans ac) (q.next.trans ac)
  have kd := ExplicitCurve.pays_call (H 2) K (E c)
  have hi : H 6 K (E b) ≤ H 8 K b :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ 16).trans cost)
  have act := axes.weaken (sites_mono (E.grows c)) price kd le_rfl
  refine ⟨E c,(E.grows _).trans (ac.trans (E.grows _)),kd.trans (kc.trans hi),
    shift T m g,FrameSide.push hg,?_,?_⟩
  · intro s hs
    rw [frame_drift T m g (FrameSide.shift_chart m hm s)]
    exact act _ hs
  rw [← frame_mass T m] at cover
  refine (mass_mono T.wt_nn ?_).trans cover
  intro i e
  have eq : (frame T m).colors (Pencil.frameRow T m i) = T.colors i ∘ m :=
    funext (Pencil.frame_colors T m i)
  exact ⟨eq.symm ▸ e.1,e.2.trans_le (Regular.threshold_rate big le_rfl la ha)⟩

#print axioms window
end ConcreteF.LinearChild
