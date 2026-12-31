import LinearAnchorTest

open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.Oblique
open ConcreteF.TriEnergy.Signed (atCore)
open RatFunc (C)
open ExplicitCurve (E)
noncomputable section
open ConcreteF.Windows.Second.LineTest
namespace ConcreteF.Windows.Second.RayAnchor
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x y : ℕ} {a : First T x} {b : Second a y}
variable (w : b.RayAnchor) {m : Posn Ground} (ax : LinearChild.Axis m b.rayStart)
    {c d e r : Ground}
include ax
theorem pivot_small : small omegaK w.sampleSize m :=
  ax.short.mono ((jump_order (by decide : 11001 ≤ 40000) _).trans
    (w.low.trans ((jump 20).grows _)))
theorem rare (core : Core T) (q : Paint)
    (hc : c ≠ 0) (mc : C c ∈ opSet omegaK w.laterInput)
    (mr : C r ∈ opSet omegaK w.laterInput) (nr : r ≠ 1)
    (md : C d ∈ opSet omegaK w.laterInput) (me : C e ∈ opSet omegaK w.laterInput) :
    mass T.wt (fun i => w.active i ∧ ObliqueFreq.named T (m) b.rayLast q i ∧
      six (q.val ∘ T.colors i ∘ m) d e c r) ≤ 3*b.fee := by
  obtain ⟨centerVal,shortCenter,sc⟩ := ax.scale
  have ss : w.sampleSize ≤ w.laterInput := jump_order (by decide) _
  have hm : small omegaK w.laterInput m := (w.pivot_small ax).mono ss
  have paid : jump 32 w.laterInput ≤ actionDepth := (jump_order (by decide : 32 ≤ 100) _).trans
    ((w.later_bound).trans b.ray_end)
  have one : b.target ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le (b.highFine.trans (E.grows _)))
  obtain ⟨y,lo,up,f,hf,df,cover⟩ := new_pole core b.fee_big w.above_fee le_rfl b.fee_top
    w.target_input one hm mc mr md me nr paid q
  have high := w.above_later.trans lo
  have hy := b.highFine.trans ((E.grows _).trans high)
  obtain ⟨price,cap⟩ := w.after_new up
  have large := (Regular.p100 hy).trans ((jump 20).grows _)
  obtain ⟨g,hg,dg,highg⟩ := invariant large (hm.mono (lo.trans ((jump 20).grows _))) price
    core.tests core.expand (price.trans b.ray_end) q
  obtain ⟨v,mv,win,test⟩ := w.scalar (((jump 40).grows _).trans lo) cap core
  have center := opSet_mono _ (b.higherTest.trans ((E.grows _).trans high))
    (opSet_mono _ (jump_order (by decide : 11001 ≤ 20000) _) shortCenter)
  have motion (r : Groundˣ) (hr : C r.val ∈ opSet omegaK (jump 20 y)) :
      rootNorm T (shift T (act m 0 r) g-g) ≤ b.target :=
    (dg r hr).trans (WordEst.inv_mono ((Regular.p100 b.highFine).trans (E.grows _))
      (high.trans ((jump 20).grows _)))
  obtain ⟨h,unit,miss,dr⟩ := ObliqueMixed.blend b.highFine high b.room_for_mix
    (b.fine_bar.trans b.bar_small) b.fine_bar le_rfl hc (opSet_mono _ lo mc)
    center mv win hf hg df motion
  have scale : Signed.Scales (Row.motion (1 : RatFunc Ground)) (act m centerVal) := by
    have eq : Row.motion (1 : RatFunc Ground) = Signed.moveConst := by
      funext u
      simp [Row.motion,Signed.moveConst]
    rw [eq]
    exact sc
  have ex := (test _ scale h unit (dr.trans b.fine_allowance)).trans b.fee_star
  refine (mass_mono T.wt_nn ?_).trans
    ((mass_or T.wt_nn cover (mass_or T.wt_nn miss.le ex)).trans_eq (by unfold fee; ring))
  rintro i ⟨onSide,named,labels⟩
  rcases lt_or_ge (atCore T f i) b.bar with low|yes
  · exact .inl ⟨labels,low⟩
  right
  rcases lt_or_ge (atCore T h i) (JointWindow.level b.fee b.bar) with bad|good
  · exact .inl ⟨yes,b.bar_half.trans_eq (highg i named).symm,bad⟩
  exact .inr ⟨onSide,b.after_mix.trans good⟩

#print axioms rare
end ConcreteF.Windows.Second.RayAnchor
