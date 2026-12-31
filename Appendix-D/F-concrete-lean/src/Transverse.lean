import JointShifts
import SupportPrice

/-!
# Exclusion in a direction transverse to the supporting line

We combine two commuting shifts first and apply the disjoint-translate
bound to the resulting single function. Consequently neither of the
two original directions needs to lie in the original plane. Only their
sum must be transverse. The output tests allow a whole finite window,
specified by its arithmetic depth.
-/
open scoped Classical
open ExplicitCurve (P E)
open RationalSections.LabelHeight
open RationalSections.Localization (PrimeOf)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Signed (Places atCore addWin)
open ConcreteF.JointWindow (Valid UnitVector Across)
open ConcreteF.Child (rate reps)
noncomputable section
namespace ConcreteF.Transverse
set_option maxHeartbeats 1150000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {T : Table Ground} {N d x : ℕ} {W : T.Active → Prop} {S : Places}
    {o h l y : RatFunc Ground} {f g : T.Point → ℝ} {c : Fin 4}
    {β τ v η : ℝ}

def Avoid (T : Table Ground) (W : T.Active → Prop) (y h : RatFunc Ground)
    (c : Fin 4) (d : ℕ) :=
  ∀ i, W i → T.colors i y = c ∧ ∀ s : Ground, s ≠ 0 →
    RatFunc.C s ∈ opSet omegaK d → T.colors i (y + RatFunc.C s*h) ≠ c

theorem rev (h : RatFunc Ground) (s t : Ground) :
    (Row.motion h t * (Row.motion h s)⁻¹)⁻¹ = Row.motion h (s-t) := by
  have z : Row.motion h 0 = 1 := by ext1 a; simp [Row.motion]
  have neg : Row.motion h (-t) = (Row.motion h t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←Row.motion_add,neg_add_cancel,z]
  rw [mul_inv_rev,inv_inv,sub_eq_add_neg,Row.motion_add,neg]

theorem disjoint (ban : Avoid T W y h c (d+1)) (s : Fin N → Ground)
    (inj : Function.Injective s) (short : ∀ j, RatFunc.C (s j) ∈ opSet omegaK d)
    (i) (hi : W i) : noReturn T W (Row.motion h ∘ s) i := by
  refine ⟨hi,?_⟩
  intro a b ne j hj eq
  have h0 := T.read_act (Row.motion h (s b) * (Row.motion h (s a))⁻¹) (row T T.core i) y
  simp only [Function.comp_apply] at eq
  rw [eq,rev] at h0
  change T.colors j y = T.colors i (Row.motion h (s a-s b) y) at h0
  rw [Row.motion,translation_apply,add_comm (RatFunc.C _ * _)] at h0
  apply (ban i hi).2 (s a-s b) (sub_ne_zero.mpr (inj.ne ne)) _ (h0.symm.trans (ban j hj).1)
  rw [map_sub]
  exact opSet_sub (short a) (short b)

theorem one (ban : Avoid T W y h c (d+1))
    (b : 0 < β) (b1 : β ≤ 1) (t : 0 < τ)
    (pick : ∃ a : Fin (reps β τ) → Ground, Function.Injective a ∧
      ∀ i, a i ∈ addWin S v d)
    (good : UnitVector T g) (act : Across T g (Row.motion h) S v d (rate β τ)) :
    mass T.wt (fun i => W i ∧ τ ≤ atCore T g i) ≤ β := by
  obtain ⟨a,inj,m⟩ := pick
  have h := ChildSide.no_return (Child.reps_pos b t) W (Row.motion h ∘ a) good t
    (Child.returns_bound b b1 t) (fun j => act _ (m j))
  exact (mass_mono T.wt_nn (fun i v => ⟨disjoint ban a inj
    (fun j => (Signed.mem_addWin.mp (m j)).1) i v.1,v.2⟩)).trans h

theorem two (ban : Avoid T W y (h+l) c (d+1)) (ok : Valid β τ η) (p : 0 < v)
    (error : 2*η ≤ rate β (JointWindow.level β τ))
    (pick : ∃ a : Fin (reps β (JointWindow.level β τ)) → Ground, Function.Injective a ∧
      ∀ i, a i ∈ addWin S (JointWindow.shrink β τ η v) d)
    (hf : UnitVector T f) (hg : UnitVector T g)
    (df : Across T f (Row.motion h) S v (JointWindow.budget β τ η d)
      (4*JointWindow.step β τ η))
    (dg : Across T g (Row.motion l) S v (JointWindow.budget β τ η d)
      (4*JointWindow.step β τ η)) :
    mass T.wt (fun i => W i ∧ τ ≤ atCore T f i ∧ τ ≤ atCore T g i) ≤ 2*β := by
  obtain ⟨u,unit,covered,drift⟩ := JointWindow.sum_directions ok p hf hg df dg
  have low := one ban ok.pos ok.small ok.level_pos pick unit
    (drift.weaken (Finset.Subset.refl _) le_rfl le_rfl error)
  rw [two_mul]
  refine le_trans (mass_mono T.wt_nn ?_) (mass_or T.wt_nn covered.le low)
  rintro i ⟨w,left,right⟩
  rcases lt_or_ge (atCore T u i) (JointWindow.level β τ) with v|v
  · exact .inl ⟨right,left,v⟩
  exact .inr ⟨w,v⟩

theorem of_line (out : ¬runs 0 l h) (line : runs o l y)
    (hy : isSection y) (hh : isSection h)
    (ys : y ∈ opSet omegaK d) (hs : h ∈ opSet omegaK d)
    (color : ∀ i, W i → T.colors i y = c)
    (only : ∀ i, W i → ∀ R ∈ opSet omegaK (d+2), isSection R →
      T.colors i R = c → runs o l R) : Avoid T W y h c d := by
  intro i hi
  refine ⟨color i hi,fun s ne sm same => ?_⟩
  have e : runs o l (y+RatFunc.C s*h) := only i hi _
    (opSet_add (opSet_mono _ (Nat.le_succ _) ys) (opSet_mul sm hs))
    (hy.add (hh.scale s)) same
  apply out
  obtain ⟨a,ya⟩ := line
  obtain ⟨b,eb⟩ := e
  rw [ya] at eb
  refine ⟨(b-a)/s,?_⟩
  have nz := (map_ne_zero RatFunc.C).mpr ne
  rw [zero_add,map_div₀,map_sub]
  field_simp
  linear_combination eb

#print axioms disjoint
#print axioms one
#print axioms two
#print axioms of_line
end ConcreteF.Transverse
