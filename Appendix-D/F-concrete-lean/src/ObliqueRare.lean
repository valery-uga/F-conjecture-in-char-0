import ObliqueAmount

/-!
# Two new partners cannot both have the first color often

The two base witnesses give a single vector contracting translations
along the original Hesse line. The mass estimate is uniform in the
new pole, so it can be integrated against the scalar law.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.Oblique
open ConcreteF.TriEnergy.Signed (atCore)
open RatFunc (C)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Second.LineTest
set_option maxHeartbeats 1500000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} {b : Second a y}
    {p : b.scales.Draw} {j : TripleIndex} (w : b.LineTest p j)
    {c d e r : Ground}

theorem pivot_small (k : Bool) : small omegaK w.sampleSize (b.flatChart p j k) :=
  (b.pivot_price p (pivot j k)).mono (b.to_flat.trans
    (b.flat_cap.trans ((jump_order (by decide : 10005 ≤ 40000) _).trans
      (w.low.trans ((jump 20).grows _)))))

theorem rare (core : Core T) (tight : w.Tight) (k : Bool) (q : Paint)
    (hc : c ≠ 0) (mc : C c ∈ opSet omegaK w.laterInput)
    (mr : C r ∈ opSet omegaK w.laterInput) (nr : r ≠ 1)
    (md : C d ∈ opSet omegaK w.laterInput) (me : C e ∈ opSet omegaK w.laterInput) :
    mass T.wt (fun i => w.active i ∧ ObliqueFreq.named T (b.flatChart p j k) b.lastDepth q i ∧
      six (q.val ∘ T.colors i ∘ b.flatChart p j k) d e c r) ≤ 3*b.fee := by
  let m := b.flatChart p j k
  have ss : w.sampleSize ≤ w.laterInput := jump_order (by decide) _
  have hm : small omegaK w.laterInput m := (w.pivot_small k).mono ss
  have paid : jump 32 w.laterInput ≤ actionDepth := (jump_order (by decide : 32 ≤ 100) _).trans
    ((w.later_bound tight).trans b.end_price)
  have one : b.target ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le (b.highFine.trans (E.grows _)))
  obtain ⟨y,lo,up,f,hf,df,cover⟩ := new_pole core b.fee_big w.above_fee le_rfl b.fee_top
    w.target_input one hm mc mr md me nr paid q
  have high := w.above_later.trans lo
  have hy := b.highFine.trans ((E.grows _).trans high)
  obtain ⟨price,cap⟩ := w.after_new tight up
  have large := (Regular.p100 hy).trans ((jump 20).grows _)
  obtain ⟨g,hg,dg,highg⟩ := invariant large (hm.mono (lo.trans ((jump 20).grows _))) price
    core.tests core.expand (price.trans b.end_price) q
  obtain ⟨v,mv,win,test⟩ := w.scalar (((jump 40).grows _).trans lo) cap core
  have center := opSet_mono _ (b.higherTest.trans ((E.grows _).trans high))
    (b.center_short p j k)
  have motion (r : Groundˣ) (hr : C r.val ∈ opSet omegaK (jump 20 y)) :
      rootNorm T (shift T (act m 0 r) g-g) ≤ b.target :=
    (dg r hr).trans (WordEst.inv_mono ((Regular.p100 b.highFine).trans (E.grows _))
      (high.trans ((jump 20).grows _)))
  obtain ⟨h,unit,miss,dr⟩ := ObliqueMixed.blend b.highFine high b.room_for_mix
    (b.fine_bar.trans b.bar_small) b.fine_bar le_rfl hc (opSet_mono _ lo mc)
    center mv win hf hg df motion
  have ex := (test _ (b.center_scales p j k) h unit (dr.trans b.fine_allowance)).trans b.fee_star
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
end ConcreteF.Windows.Second.LineTest
