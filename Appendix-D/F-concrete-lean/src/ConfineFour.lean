import ConfineCommon

/-!
# From four endpoint comparisons to one witness for the supporting line

Average the two functions obtained at each point and keep both possible
same-color pairs. A common additive and multiplicative witness works
simultaneously for every requested short center on that line.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites width width_small width_pos)
open ConcreteF.TriEnergy.Signed (Places)
open ConcreteF.TriEnergy.Tree (pairWeight)
open ConcreteF.JointWindow (Near UnitVector Valid)
open ConcreteF.TwoCenter (dilation)
noncomputable section
namespace ConcreteF.Confine
set_option maxHeartbeats 1200000
set_option maxRecDepth 4300
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

def mid (β : ℝ) := namedLevel β / 2
def finalLevel (β : ℝ) := JointWindow.level β (mid β) / 2
def driftIn (β η : ℝ) := JointWindow.input β (mid β) (η/2)
def depthIn (β η : ℝ) (D : ℕ) := JointWindow.budget β (mid β) (η/2) (D+2)
def widthOut (d : ℕ) (β η v : ℝ) :=
  TriEnergy.Pencil.shrink d (JointWindow.shrink β (mid β) (η/2) v)

def PairLarge (T : Table Ground) (f : Fin 2 → T.Point → ℝ) (β : ℝ) (i : T.Active) :=
  mid β ≤ f 0 (row T T.core i) ∧ mid β ≤ f 1 (row T T.core i)

variable {T : Table Ground} {W : T.Active → Prop} {S : Places} {c d D : ℕ}
    {y z : Points} {β v η : ℝ} {o h : RatFunc Ground}

structure AtTwo (T : Table Ground) (y : Points) (S : Places) (v : ℝ) (D : ℕ) (η : ℝ)
    (f : Fin 2 → T.Point → ℝ) : Prop where
  unit : ∀ i, UnitVector T (f i)
  moves : ∀ i, Near T (f i) (dilation (y i)) S v D η

theorem average_four (h : ∀ k, PairCoverage T W y z k c D β η) :
    ∃ f g : Fin 2 → T.Point → ℝ,
      AtTwo T y (sites c) (width c) D η f ∧ AtTwo T z (sites c) (width c) D η g ∧
      mass T.wt (fun r => W r ∧ ¬(PairLarge T f β r ∨ PairLarge T g β r)) ≤ 4*β := by
  choose a miss spec using h
  let F (i j : Fin 2) := a (i,j) 0
  let G (i j : Fin 2) := a (j,i) 1
  let f (i) := mix T pairWeight (F i)
  let g (i) := mix T pairWeight (G i)
  have fu (i j) : UnitVector T (F i j) := (spec (i,j) 0).1
  have gu (i j) : UnitVector T (G i j) := (spec (j,i) 1).1
  have fm (i j) : Near T (F i j) (dilation (y i)) (sites c) (width c) D η :=
    (spec (i,j) 0).2
  have gm (i j) : Near T (G i j) (dilation (z i)) (sites c) (width c) D η :=
    (spec (j,i) 1).2
  refine ⟨f,g,⟨fun i => unit_pair (fu i),fun i => near_pair (fu i) (fm i)⟩,
    ⟨fun i => unit_pair (gu i),fun i => near_pair (gu i) (gm i)⟩,?_⟩
  let bad := fun k r => W r ∧ ∀ j, a k j (row T T.core r) < namedLevel β
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le T.wt T.wt_nn bad).trans ?_)
  · rintro r ⟨hw,ne⟩
    have no (b : Fin 2 → T.Point → ℝ) (l : ¬PairLarge T b β r) :
        ∃ j, b j (row T T.core r) < mid β := by
      by_contra! all
      exact l ⟨all 0,all 1⟩
    obtain ⟨i,fi⟩ := no f (fun t => ne (.inl t))
    obtain ⟨j,gj⟩ := no g (fun t => ne (.inr t))
    refine ⟨(i,j),hw,?_⟩
    intro k
    fin_cases k
    · exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
        ((half_point (fu i) j _).trans_lt fi)
    exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
      ((half_point (gu j) i _).trans_lt gj)
  refine (Finset.sum_le_sum (fun k _ => (miss k).le)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card Edge = 4 by decide]
  norm_num

theorem valid (hb : 0 < β) (ht : β ≤ 1) (he : 0 < η) (he1 : η ≤ 1) :
    Valid β (mid β) (η/2) := by
  refine ⟨hb,ht,by unfold mid namedLevel; positivity,?_,by positivity,by linarith⟩
  unfold mid namedLevel
  linarith only [pow_le_one₀ hb.le ht (n:=3)]

theorem obtain_one (p : Valid β (mid β) (η/2))
    (hs : S.Nonempty) (hv : 0 < v) (ho : v ≤ 1)
    (big : primeP ≤ d) (room : d+5 ≤ D)
    (short : ∀ i, y i ∈ opSet omegaK d)
    (line : ∀ i, runs o h (y i)) (ne : y 0 ≠ y 1)
    {f : Fin 2 → T.Point → ℝ} (a : AtTwo T y S v (depthIn β η D) (driftIn β η) f) :
    ∃ w : T.Point → ℝ, UnitVector T w ∧ Joint T w S (widthOut d β η v) d D η o h ∧
      mass T.wt (fun i => PairLarge T f β i ∧
         w (row T T.core i) < JointWindow.level β (mid β)) ≤ β := by
  have pair : JointWindow.Pair (Row.motion (y 1-y 0)) (dilation (y 0)) (dilation (y 1)) := by
    simpa only [add_sub_cancel] using JointWindow.point_pair (y 0) (y 1-y 0)
  obtain ⟨w,s⟩ := JointWindow.combine (d:=D+2) pair p hs hv ho (a.unit 0)
    (a.unit 1) (a.moves 0) (a.moves 1)
  have pos := JointWindow.inner_pos hv (JointWindow.steps β (mid β) (η/2))
  have joint := on_line big room pos.le (by linarith only [p.drift] : 0 ≤ η)
    (short 0) (short 1) ne (line 0) (line 1) s.unit s.dilate s.translate
  refine ⟨w,s.unit,joint,le_trans (mass_mono T.wt_nn ?_) s.covered.le⟩
  exact fun i e => ⟨e.1.1,e.1.2,e.2⟩

theorem combine_four (p : Valid β (mid β) (η/2))
    (big : primeP ≤ d) (room : d+5 ≤ D) (large : primeP ≤ c)
    (hy : ∀ i, y i ∈ opSet omegaK d) (hz : ∀ i, z i ∈ opSet omegaK d)
    (ly : ∀ i, runs o h (y i)) (lz : ∀ i, runs o h (z i))
    (ny : y 0 ≠ y 1) (nz : z 0 ≠ z 1)
    (data : ∀ k, PairCoverage T W y z k c (depthIn β η D) β (driftIn β η)) :
    ∃ w : T.Point → ℝ, UnitVector T w ∧ Joint T w (sites c)
      (widthOut d β η (width c)) d D η o h ∧
      mass T.wt (fun i => W i ∧ w (row T T.core i) < finalLevel β) ≤ 6*β := by
  obtain ⟨a,b,left,right,fail⟩ := average_four data
  have sitesLive : (sites c).Nonempty :=
    Finset.nonempty_coe_sort.mp (TriEnergy.Residual.FixedField.sites_nonempty _)
  have lo := width_pos large
  have hi := (width_small large).le.trans (by norm_num : (1:ℝ)/10 ≤ 1)
  obtain ⟨w,wu,wj,wl⟩ := obtain_one p sitesLive lo hi big room hy ly ny left
  obtain ⟨r,ru,rj,rl⟩ := obtain_one p sitesLive lo hi big room hz lz nz right
  let F : Fin 2 → T.Point → ℝ := ![w,r]
  have f (i) : UnitVector T (F i) := by fin_cases i; exact wu; exact ru
  have j (i) : Joint T (F i) (sites c) (widthOut d β η (width c)) d D η o h := by
    fin_cases i; exact wj; exact rj
  refine ⟨mix T pairWeight F,unit_pair f,joint_pair f j,
    le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn fail
      (mass_or T.wt_nn wl rl)).trans_eq (by ring))⟩
  rintro i ⟨good,low⟩
  by_cases a1 : PairLarge T a β i
  · exact .inr (.inl ⟨a1,(div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
      ((half_point f 0 _).trans_lt low)⟩)
  by_cases b1 : PairLarge T b β i
  · exact .inr (.inr ⟨b1,(div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
      ((half_point f 1 _).trans_lt low)⟩)
  exact .inl ⟨good,fun e => e.elim a1 b1⟩

#print axioms average_four
#print axioms obtain_one
#print axioms combine_four
end ConcreteF.Confine
