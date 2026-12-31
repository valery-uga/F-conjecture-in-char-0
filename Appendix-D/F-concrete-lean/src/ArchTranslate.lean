import ArchAlign

/-! Translation of the base variable preserves the named certificate and its finite arithmetic bounds. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}

open RationalSections.LabelHeight (lin sub_const sub_var)
open ConcreteF.SecondChart (sec seen_three)

def variableAt (c : Ground) := X + C c

theorem shift_X (c : Ground) : baseShift c X = variableAt c := by
  rw [baseShift_apply,sub_var]; simp [variableAt]

theorem translated (hc : C c ∈ opSet omegaK y) (xy : x ≤ y) (i : T.Active)
    (h : childAt T x i) (same : T.colors i (variableAt c) = T.colors i X) :
    eligible T (y+2) (baseShift c) i := by
  have eq : (frame T (baseShift c)).colors (frameRow T (baseShift c) i) = T.colors i ∘ baseShift c :=
    funext (frame_colors _ _ i)
  unfold eligible childAt
  rw [eq]
  constructor
  · rw [seen_three]
    simp only [Function.comp_apply,shift_X,same]
    simpa only [baseShift_apply,map_zero,map_one] using seen_three.mp h.1
  have neg : C (-c) ∈ opSet omegaK (y+1) := by rw [map_neg]; exact opSet_neg hc
  refine h.2.map (small_baseShift neg) ?_ ?_
  · intro z hz
    obtain ⟨⟨a,b⟩,mem,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb⟩ := ((mem_points _).mp mem).mono xy
    have m : C (b-a*c) ∈ opSet omegaK (y+2) := by
      rw [map_sub,map_mul]; exact opSet_sub (opSet_mono _ (Nat.le_succ _) hb) (opSet_mul ha hc)
    refine Finset.mem_image.mpr
      ⟨_,(mem_points (a,b-a*c)).mpr ⟨opSet_mono _ (Nat.le_add_right _ 2) ha,m⟩,?_⟩
    simp only [sec,lin,baseShift_apply,map_add,map_mul,sub_const,sub_var,Units.val_one,map_one,map_neg,map_sub]
    ring
  intro z _
  rw [Function.comp_apply,←Equiv.Perm.mul_apply,← baseShift_add,add_neg_cancel,zero_base]
  rfl

theorem align_second (core : Core T) (big : primeP ≤ x) (xy : x ≤ y)
    (ν : InfinitePlace Ground) (hc : C c ∈ opSet omegaK y)
    {b' n' : ℕ}
    (a : Call T (y+2) (baseShift c) w n (commonLevel (seed y)) (45*loss (seed y)) (2*loss b))
    (f : Call T x (baseShift 0) r n' (commonLevel (seed x)) (45*loss (seed x)) (2*loss b'))
    (low : jump 1011 (seed y) ≤ b) (bw : b ≤ w) (wb : w ≤ b') (br : b' ≤ r)
    (room : r ≤ actionDepth) (past : E (E r) ≤ n) (dep : E (E r) ≤ n') :
    mass T.wt (fun i => (childAt T x i ∧ T.colors i (variableAt c) = T.colors i X ∧
      f.covered ν i) ∧ ¬a.covered ν i) ≤ 46*loss (seed y) := by
  have hp := big.trans xy
  have hu : primeP ≤ seed y := hp.trans ((jump 40).grows _)
  have hb := hu.trans (((jump 1011).grows _).trans low)
  have hq : primeP ≤ matchAt (seed y) := hu.trans ((jump 600).grows _)
  have hw := hb.trans bw
  have hr := (hw.trans wb).trans br
  have nn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pos hb).le
  have nn' := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pos (hw.trans wb)).le
  obtain ⟨qb,rate,lev,inv⟩ := call_rate hu low
  have le : commonLevel (seed y) ≤ commonLevel (seed x) :=
    WordEst.inv_mono (p100 (big.trans (((jump 40).grows _).trans
      (((jump 585).grows _).trans (E.grows _))))) (E.mono ((jump 585).mono ((jump 40).mono xy)))
  have xp : x ≤ matchAt (seed y) := xy.trans (((jump 40).grows _).trans ((jump 600).grows _))
  refine (a.compare (ν:=ν) core hq (qb.trans (bw.trans (wb.trans br))) room le_rfl le_rfl hr
    hw (wb.trans br) past dep nn rate nn' (call_rate hu (low.trans (bw.trans wb))).2.1
    lev (lev.trans le) (f.constant nn') (fun _ h => h.1.2.mono (plane_mono xp))
    (fun i h => translated hc xy i h.1 h.2.1) (fun _ h => h.2.2 0)).trans ?_
  exact (add_le_add le_rfl inv).trans_eq (by ring)

#print axioms align_second
end ConcreteF.Windows.Arch

