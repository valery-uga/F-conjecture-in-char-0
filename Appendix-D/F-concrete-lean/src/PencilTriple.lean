import PencilAlgebraPair
import JointCombine

/-!
# Joint motion of three nonconcurrent sides

The first averaging gains one shift. The second gains an independent
shift while preserving the first. The resulting function responds to
all bounded row shifts and all bounded row dilations with the same
width and the requested drift.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.SecondChart ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Signed (Places)
open ConcreteF.JointWindow
noncomputable section
namespace ConcreteF.Pencil
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP

def secondRate (β τ η : ℝ) := input β (level β τ) (η/3)
def initialRate (β τ η : ℝ) := input β τ (secondRate β τ η)
def lateCost (β τ η : ℝ) (D : ℕ) := budget β (level β τ) (η/3) (D+2)
def fullCost (β τ η : ℝ) (D : ℕ) := budget β τ (secondRate β τ η) (lateCost β τ η D)
def middleWidth (β τ η v : ℝ) := shrink β τ (secondRate β τ η) v
def lastWidth (β τ η v : ℝ) := shrink β (level β τ) (η/3) (middleWidth β τ η v)
def finalWidth (d : ℕ) (β τ η v : ℝ) := TriEnergy.Pencil.shrink d (lastWidth β τ η v)
def height (β τ : ℝ) := level β (level β τ)

def Joint (T : Table Ground) (g : T.Point → ℝ) (S : Places) (v : ℝ) (d D : ℕ) (η : ℝ) :=
  ∀ z : Pt Ground, Bdd omegaK d z →
    Across T g (rowShift z.2 z.1) S v D η ∧ Near T g (rowOp z.2 z.1) S v D η

def fail (T : Table Ground) (f g h w : T.Point → ℝ) (τ t : ℝ) (i : T.Active) :=
  τ ≤ f (row T T.core i) ∧ τ ≤ g (row T T.core i) ∧ τ ≤ h (row T T.core i) ∧
    w (row T T.core i) < t

variable {T : Table Ground} {S : Places} {β τ η v : ℝ} {d D : ℕ}
    {x y z : Pt Ground} {f g h : T.Point → ℝ}

theorem valid2 (hp : Valid β τ η) : Valid β (level β τ) (η/3) :=
  ⟨hp.pos,hp.small,hp.level_pos,hp.smaller.trans hp.unit,by linarith only [hp.drift],
   by linarith only [hp.top]⟩

theorem valid1 (hp : Valid β τ η) : Valid β τ (secondRate β τ η) :=
  ⟨hp.pos,hp.small,hp.positive,hp.unit,(valid2 hp).prior,
    (valid2 hp).input_le.trans (valid2 hp).top⟩

theorem initial_pos (hp : Valid β τ η) : 0 < initialRate β τ η := (valid1 hp).prior
theorem initial_le (hp : Valid β τ η) : initialRate β τ η ≤ η :=
  (valid1 hp).input_le.trans ((valid2 hp).input_le.trans (by linarith only [hp.drift]))

theorem width_pos (d : ℕ) (β τ η : ℝ) (hv : 0 < v) :
    0 < finalWidth d β τ η v := by
  unfold finalWidth TriEnergy.Pencil.shrink
  have m : 0 < lastWidth β τ η v :=
    inner_pos (inner_pos hv _) _
  positivity

theorem triple (hp : Valid β τ η) (hs : S.Nonempty) (hv : 0 < v) (ho : v ≤ 1)
    (big : primeP ≤ d) (room : d+5 ≤ D) (ne : det x y z ≠ 0)
    (hx : Bdd omegaK d x) (hy : Bdd omegaK d y) (hz : Bdd omegaK d z)
    (hf : UnitVector T f) (hg : UnitVector T g) (hh : UnitVector T h)
    (df : Near T f (rowOp x.2 x.1) S v (fullCost β τ η D) (initialRate β τ η))
    (dg : Near T g (rowOp y.2 y.1) S v (fullCost β τ η D) (initialRate β τ η))
    (dh : Near T h (rowOp z.2 z.1) S v (fullCost β τ η D) (initialRate β τ η)) :
    ∃ w : T.Point → ℝ, UnitVector T w ∧ Joint T w S (finalWidth d β τ η v) d D η ∧
      mass T.wt (fail T f g h w τ (height β τ)) < 2*β := by
  have h₂ := valid2 hp
  have h₁ := valid1 hp
  obtain ⟨b,c⟩ := combine (d := lateCost β τ η D) (TriEnergy.Pencil.pair x y) h₁
    hs hv ho hg hf dg df
  have wpos : 0 < middleWidth β τ η v := inner_pos hv _
  have wle : middleWidth β τ η v ≤ v := inner_le hv _
  have dr : Near T h (rowOp z.2 z.1) S (middleWidth β τ η v)
      (lateCost β τ η D) (secondRate β τ η) :=
    dh.weaken (Finset.Subset.refl _) wle (Nat.le_add_right _ _) h₁.input_le
  obtain ⟨w,k⟩ := combine (d:=D+2) (TriEnergy.Pencil.pair x z) h₂
    hs wpos (wle.trans ho) hh c.unit dr c.dilate
  have saved := k.keep (fun a b => rowShift_commute _ _ a _ _ b) c.translate
  have left : Across T w (TriEnergy.Pencil.delta x y) S (lastWidth β τ η v) (D+2) (η/3) :=
    saved.weaken (Finset.Subset.refl _) (inner_le wpos _) (Nat.le_add_right _ _) h₂.input_le
  refine ⟨w,k.unit,?_,?_⟩
  · exact TriEnergy.Pencil.transfer_all big room ne hx hy hz (inner_pos wpos _).le hp.drift.le
      k.unit.finite k.dilate left k.translate
  refine lt_of_le_of_lt (mass_mono T.wt_nn ?_)
    ((mass_union_le T.wt_nn _ _).trans_lt ((add_lt_add c.covered k.covered).trans_eq
      (two_mul β).symm))
  rintro i ⟨l,r,u,miss⟩
  rcases lt_or_ge (b (row T T.core i)) (level β τ) with low|high
  · exact .inl ⟨r,l,low⟩
  exact .inr ⟨hp.smaller.trans u,high,miss⟩

#print axioms triple
#print axioms width_pos
#print axioms initial_le
end ConcreteF.Pencil
