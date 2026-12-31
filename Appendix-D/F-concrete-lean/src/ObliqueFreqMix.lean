import FlatLast

/-!
# From affine scalar tests to vector drift

The scalar test is the pairing with the normalized difference vector.
All shifts act on the original table, with its possibly vanishing weights.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.JointWindow (UnitVector)
open ConcreteF.TwoCenter (dilation dilation_apply dilation_mul)
open RationalSections.LabelHeight (sub_const)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.ObliqueFreq

set_option maxHeartbeats 800000
set_option maxRecDepth 4200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {L : RayLaw.Law Ground} {m : Posn Ground}
    {d : ℕ} {h a b : Ground}

def mean (T : Table Ground) (L : RayLaw.Law Ground) (F : Ground → T.Point → ℝ) :=
  mix T L.p (fun i => F i.val)

theorem mean_unit {F : Ground → T.Point → ℝ} (unit : ∀ i, UnitVector T (F i)) :
    UnitVector T (mean T L F) :=
  ⟨finiteVec_mix T _ (fun i => (unit i.val).finite),mix_nn T L.law (fun i => (unit i.val).nn),
    fun j => L.law.le (fun i => (unit i.val).upper j),
    (rootNorm_mix_le T L.law (fun i => (unit i.val).finite)).trans
      (L.law.le fun i => (unit i.val).norm)⟩

theorem mean_drift {F : Ground → T.Point → ℝ} (unit : ∀ i, UnitVector T (F i))
    {A : Ground → Ground} {g : Posn Ground} (equiv : ∀ i, shift T g (F i) = F (A i))
    {e : ℝ} (he : 0 ≤ e)
    (stable : ∀ f : Ground → ℝ, (∀ x, |f x| ≤ 1) →
      |L.avg (fun x => f (A x)) - L.avg f| ≤ e) :
    rootNorm T (shift T g (mean T L F) - mean T L F) ≤ e := by
  let J := shift T g (mean T L F) - mean T L F
  have h := (mean_unit (L := L) unit).finite
  have hj : FiniteVec T J := (h.shift g).sub h
  change rootNorm T J ≤ e
  rcases (rootNorm_nn T J).eq_or_lt with eq|pos
  · exact eq.ge.trans he
  let v := (rootNorm T J)⁻¹ • J
  have hv : FiniteVec T v := hj.smul _
  have vn : rootNorm T v = 1 := by
    rw [show v = _ from rfl,rootNorm_smul,abs_of_nonneg (inv_nonneg.mpr pos.le),
      inv_mul_cancel₀ pos.ne']
  let f := fun x => pair T (F x) v
  have cap (x) : |f x| ≤ 1 := by
    refine (pair_le T (unit x).finite hv).trans ?_
    rw [vn,mul_one]
    exact (unit x).norm
  have eq : pair T J v = L.avg (fun i => f (A i)) - L.avg f := by
    unfold J
    rw [pair_sub_left T (h.shift g) h]
    have hg : shift T g (mean T L F) = mean T L (fun i => F (A i)) := by
      funext j
      exact wgt_congr L.p fun i => congrFun (equiv i.val) j
    rw [hg,mean,mean,pair_mix_left T L.p (fun i => (unit (A i.val)).finite),
      pair_mix_left T L.p (fun i => (unit i.val).finite)]
    rfl
  have value : pair T J v = rootNorm T J := by
    unfold v
    rw [pair_smul_right,pair_self,←rootNorm_sq,sq,inv_mul_cancel_left₀ pos.ne']
  exact value.ge.trans ((le_abs_self _).trans (eq ▸ stable f cap : |pair T J v| ≤ e))

theorem conjugate (hm : small omegaK d m) (x : RatFunc Ground) (r : Groundˣ) :
    dilation (m x) r * m = m * dilation x r := by
  obtain ⟨a,b,u,v,_,_,_,_,rfl⟩ := hm.represent
  ext1 z
  simp only [Equiv.Perm.mul_apply,dilation_apply,motion_apply,map_add,map_mul,map_sub,sub_const]
  ring

/-- The multiplier taking the second endpoint to the sampled label. -/
def ratio (h w : Ground) := (w-h)/(1-h-h)

theorem ratio_target (hh : h = 0 ∨ h = 1) (w : Ground)
    {s : Groundˣ} (hs : (s:Ground) = ratio h w) :
    dilation (C h*X) s (C (1-h)*X) = C w*X := by
  rw [dilation_apply,hs,ratio]
  rcases hh with rfl|rfl <;> simp
  ring

def term (T : Table Ground) (m : Posn Ground) (v : T.Point → ℝ) (h q : Ground) :=
  if hq : q ≠ 0 then shift T (m * dilation (C h*X) (Units.mk0 q hq)) v else 0

theorem term_unit {v : T.Point → ℝ} (hv : UnitVector T v) (m : Posn Ground) (h q : Ground) :
    UnitVector T (term T m v h q) := by
  unfold term
  split
  · exact ⟨hv.finite.shift _,shift_nonneg T _ hv.nn,fun _ => hv.upper _,
      (rootNorm_shift T _ _).le.trans hv.norm⟩
  exact ⟨finiteVec_zero T,le_rfl,fun _ => zero_le_one,(rootNorm_zero _).le.trans zero_le_one⟩

theorem term_shift (hm : small omegaK d m) (v : T.Point → ℝ) (h q : Ground) (r : Groundˣ) :
    shift T (dilation (m (C h*X)) r) (term T m v h q) = term T m v h (r.val*q) := by
  by_cases hq : q ≠ 0
  · have nz := mul_ne_zero r.ne_zero hq
    have eq : r * Units.mk0 q hq = Units.mk0 (r.val*q) nz := Units.ext rfl
    rw [term,dif_pos hq,term,dif_pos nz,←shift_mul,←mul_assoc,conjugate hm,
      mul_assoc,←dilation_mul,eq]
  rw [not_ne_iff.mp hq,mul_zero,term,dif_neg (not_not.mpr (rfl : (0:Ground) = 0)),shift_zero]

def offset (h a b r : Ground) := ((r-1)*(b-h))/a

theorem ratio_move (ha : a ≠ 0) (h b r z : Ground) :
    ratio h (a*(r*z+offset h a b r)+b) = r*ratio h (a*z+b) := by
  unfold ratio offset
  rw [mul_add,mul_div_cancel₀ _ ha,←mul_div_assoc]
  congr 1
  ring

theorem offset_mem (hh : h = 0 ∨ h = 1) (da : C a ∈ opSet omegaK d)
    (db : C b ∈ opSet omegaK d) {r : Ground} (dr : C r ∈ opSet omegaK d) :
    C (offset h a b r) ∈ opSet omegaK (d+3) := by
  have dh : C h ∈ opSet omegaK d := by
    rcases hh with rfl|rfl
    · rw [map_zero]; exact opSet_zero _ _
    rw [map_one]; exact opSet_one _ _
  rw [offset,map_div₀,map_mul,map_sub,map_sub,map_one]
  exact opSet_div (opSet_mul (opSet_sub dr (opSet_one _ _)) (opSet_sub db dh))
    (opSet_mono _ (by omega) da)

#print axioms mean_drift
#print axioms term_shift
end ConcreteF.ObliqueFreq
