import FlatRegularEx

/-!
# The last oblique side of a wrong ordering

An exit on the side between 0 and X completes a weak certificate.
Together with the copies already obtained it gives a regular certificate,
excluded by the horizontal translation estimate. Only a negative test
on that one side remains.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy
open ConcreteF.Child (loss)
open RatFunc (X)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)

def lastDepth := jump 69000 b.clock
def fullDepth := jump 7 b.lastDepth

theorem to_last : FrameSide.limit b.flatDepth ≤ b.lastDepth :=
  ((jump 50003).mono b.flat_cap).trans (jump_comp (by decide) (by decide))

theorem to_full : jump 8 b.fullDepth+3 ≤ b.boardDepth := by
  have c : b.fullDepth ≤ jump 69001 b.clock :=
    jump_comp (by decide : 7 < 69001) (by decide : 69000 < 69001)
  have d : jump 8 b.fullDepth ≤ jump 69002 b.clock :=
    ((jump 8).mono c).trans (jump_comp (by decide) (by decide))
  exact ((Nat.add_le_add d (by decide : 3 ≤ 9)).trans
    (RayStage.prep b.large (by decide : 69002 < 70000))).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem to_flat : b.startChild ≤ b.flatDepth := (jump 28).grows _
theorem flat_last : b.flatDepth ≤ b.lastDepth := ((jump 50003).grows _).trans b.to_last

variable {b} {p : b.scales.Draw} {j : TripleIndex}
namespace LineTest

variable (w : b.LineTest p j) (k : Bool)

def lastSide (i : T.Active) :=
  w.found k i ∧ ¬Exit (plane b.lastDepth) (b.childColors p (pivot j k) i) 0 X

theorem if_exit {i : T.Active} (hit : w.found k i)
    (ex : Exit (plane b.lastDepth) (b.childColors p (pivot j k) i) 0 X) :
    Weak (plane b.lastDepth) (b.childColors p (pivot j k) i) ∧
      Doubles (plane b.lastDepth) (b.childColors p (pivot j k) i) := by
  obtain ⟨z,o,x⟩ := Child.X_points b.lastDepth
  have off := (Child.off_exit hit.1.2.1).mono (plane_mono (b.to_flat.trans b.flat_last))
  exact ⟨⟨0,1,X,z,o,x,SecondChart.Ordered.normalized hit.1.1.2,off,ex,
    hit.2.mono (plane_mono b.to_last)⟩,hit.1.2.2.mono (plane_mono b.flat_last)⟩

theorem exits (core : Core T) :
    mass T.wt (fun i => w.found k i ∧ ¬w.lastSide k i) ≤ 6*loss := by
  have lo := b.to_flat.trans b.flat_last
  have big := b.start_large.trans lo
  have paid : b.fullDepth ≤ actionDepth :=
    ((jump 8).grows _).trans ((Nat.le_add_right _ 3).trans
      (b.to_full.trans b.lateReady.room))
  have low := (Third.complete core big (le_refl b.fullDepth) paid
    ((b.pivot_price p (pivot j k)).mono lo)).trans (Child.loss_low big)
  have high := b.cert_small p j k core (lo.trans ((jump 7).grows _)) b.to_full
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn low high).trans_eq (by ring))
  rintro i ⟨hit,no⟩
  have exit : Exit (plane b.lastDepth) (b.childColors p (pivot j k) i) 0 X :=
    Classical.byContradiction fun e => no ⟨hit,e⟩
  obtain ⟨weak,dou⟩ := w.if_exit k hit exit
  by_cases reg : Cert (plane b.fullDepth) (b.childColors p (pivot j k) i)
  · exact .inr ⟨hit.1.1.1.2.1,reg⟩
  exact .inl ⟨weak,dou,reg⟩

theorem except_last (core : Core T) :
    mass T.wt (fun i => w.ready k i ∧ ¬w.lastSide k i) ≤ 10*loss := by
  refine (mass_mono T.wt_nn ?_).trans
    ((mass_or T.wt_nn (w.find_q core k) (w.exits k core)).trans_eq (by ring))
  rintro i ⟨r,no⟩
  by_cases h : w.found k i
  · exact .inr ⟨h,no⟩
  exact .inl ⟨r,h⟩

theorem from_last (core : Core T) (h : ∀ l, mass T.wt (w.lastSide l) ≤ 6*loss) :
    mass T.wt (Wrong w) ≤ localLoss/8 := by
  apply w.from_ready core
  intro l
  refine (mass_mono T.wt_nn ?_).trans
    ((mass_or T.wt_nn (w.except_last l core) (h l)).trans_eq (by ring))
  intro i hit
  by_cases e : w.lastSide l i
  · exact .inr e
  exact .inl ⟨hit,e⟩

end LineTest

def LastEstimate (b : Second a y) :=
  ∀ p j, ∃ w : b.LineTest p j, ∀ k, mass T.wt (w.lastSide k) ≤ 6*loss

theorem LastEstimate.colors (core : Core T) (h : b.LastEstimate) : b.ColorEstimate := by
  intro p j
  obtain ⟨w,all⟩ := h p j
  exact ⟨w,w.from_last core all⟩

#print axioms LineTest.except_last
#print axioms LastEstimate.colors
end ConcreteF.Windows.Second
