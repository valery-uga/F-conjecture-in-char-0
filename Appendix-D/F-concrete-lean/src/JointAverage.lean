import JointWindow

/-!
# Selecting a joint average inside the prescribed local windows

The average is under translations of the second function. Its norm
and pointwise bounds are preserved, as are the earlier drift estimates
for any operations commuting with the translations.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Common
open ConcreteF.TriEnergy.Signed
open ConcreteF.TwoCenter (slow_step projected_move)
noncomputable section
namespace ConcreteF.JointWindow
set_option maxHeartbeats 1000000
set_option maxRecDepth 3800

variable {S : Places} {v e : ℝ} {d J j : ℕ}
    {U : Ground → Posn Ground} {D D' : Groundˣ → Posn Ground}
    {T : Table Ground} {f g : T.Point → ℝ}

def Near (T : Table Ground) (f : T.Point → ℝ)
    (D : Groundˣ → Posn Ground) (S : Places) (v : ℝ) (d : ℕ) (η : ℝ) :=
  ∀ r ∈ allMul S v d, rootNorm T (shift T (D r) f-f) ≤ η

def Across (T : Table Ground) (f : T.Point → ℝ)
    (U : Ground → Posn Ground) (S : Places) (v : ℝ) (d : ℕ) (η : ℝ) :=
  ∀ s ∈ addWin S v d, rootNorm T (shift T (U s) f-f) ≤ η

structure UnitVector (T : Table Ground) (f : T.Point → ℝ) : Prop where
  finite : FiniteVec T f
  nn : 0 ≤ f
  upper : ∀ i, f i ≤ 1
  norm : rootNorm T f ≤ 1

theorem UnitVector.avg (hg : UnitVector T g)
    {A : Type*} [Fintype A] {q : A → ℝ} (law : IsLaw q) (s : A → Posn Ground) :
    UnitVector T (avgShift T q s g) :=
  ⟨finiteVec_avgShift T _ _ hg.finite,avgShift_nn T law s hg.nn,
    fun i => law.le (fun a => hg.upper (T.act (s a)⁻¹ i)),
    (rootNorm_mix_shift_le T law s hg.finite).trans hg.norm⟩

theorem Near.weaken {η η' : ℝ} {S' : Places} {v' : ℝ} {b : ℕ}
    (h : Near T f D S v d η)
    (sup : S ⊆ S') (width : v' ≤ v) (dep : b ≤ d) (le : η ≤ η') :
    Near T f D S' v' b η' := by
  intro r hr
  obtain ⟨m,w⟩ := atMul.mp hr
  exact (h r (atMul.mpr ⟨opSet_mono _ dep m,fun a ha => (w a (sup ha)).trans width⟩)).trans le

theorem Across.weaken {η η' : ℝ} {S' : Places} {v' : ℝ} {b : ℕ}
    (h : Across T f U S v d η)
    (sup : S ⊆ S') (width : v' ≤ v) (dep : b ≤ d) (le : η ≤ η') :
    Across T f U S' v' b η' := by
  intro r hr
  obtain ⟨m,w⟩ := mem_addWin.mp hr
  exact (h r (mem_addWin.mpr ⟨opSet_mono _ dep m,fun a ha => (w a (sup ha)).trans width⟩)).trans le

theorem allowance {j J : ℕ} (d : ℕ) (lt : j < J) : cost d j+2 ≤ cost d J := by
  unfold cost; omega

theorem average (p : Pair U D D') (hv : 0 < v) (one : v ≤ 1)
    (he : 0 < e) (he1 : e ≤ 1) (pay : 1 < (J:ℝ)*e^2)
    (hg : UnitVector T g) (dg : Near T g D' S v (cost d J) (e^2)) :
    ∃ j < J, ∃ q : ↥(pool S v d J j U) → ℝ, IsLaw q ∧
      let b := avgShift T q Subtype.val g
      (∀ s ∈ pool S v d J j U, rootNorm T (shift T s b-b) ≤ 4*e) ∧
      Near T b D' S v (cost d j+2) (4*e) := by
  choose q law least using fun j => make_minimum T (pool_one p hv S d J j) hg.finite
  let B (j : ℕ) := avgShift T (q j) Subtype.val g
  have unit (j : ℕ) : UnitVector T (B j) := hg.avg (law j) _
  obtain ⟨j,hj,drop⟩ := slow_step (fun j => sqNorm T (B j))
    (fun _ => sqNorm_nn T _) (by rw [←rootNorm_sq]
                                 exact pow_le_one₀ (rootNorm_nn _ _) (unit _).norm) pay
  let C := pool S v d J j U
  let z := B (j+1)
  have proj : Minimum T (pool S v d J (j+1) U) g z := least (j+1)
  have inc (s : ↥C) : s.val ∈ pool S v d J (j+1) U := by
    simpa only [one_mul] using pool_add p (pool_one p hv S d J j) s.property
  have base := proj.project (law j) Subtype.val inc
  have bfin := (unit j).finite
  have zfin := (unit (j+1)).finite
  refine ⟨j,hj,q j,law j,?_,?_⟩
  · intro s hs
    have m : sqNorm T (shift T s (B j)-z) ≤ sqNorm T (shift T s (B j)) - sqNorm T z := by
      unfold B
      rw [shift_avg]
      exact proj.project (law j) _ (fun i => pool_add p hs i.property)
    apply projected_move T he he1 bfin zfin (bfin.shift s) (unit j).norm s base m drop
    rw [sub_self,rootNorm_zero]
    exact sq_nonneg _
  intro r hr
  let a := fun i : ↥C => D' r * i.val * (D' r)⁻¹
  have fit (i) : a i ∈ pool S v d J (j+1) U := pool_conj p one hr i.property
  have y := finiteVec_avgShift T (q j) a hg.finite
  have m := proj.project (law j) a fit
  have dr := dg.weaken (Finset.Subset.refl _) le_rfl (allowance d hj) le_rfl r hr
  exact projected_move T he he1 bfin zfin y (unit j).norm _ base m drop
    ((conjugate_error T (law j) Subtype.val hg.finite _).trans dr)

theorem retained {C : Finset (Posn Ground)} {q : ↥C → ℝ} (law : IsLaw q)
    (hg : UnitVector T g) {p : Posn Ground} (hc : ∀ t ∈ C, Commute p t) :
    rootNorm T (shift T p (avgShift T q Subtype.val g)-avgShift T q Subtype.val g) ≤
      rootNorm T (shift T p g-g) :=
  avgShift_commute_drift T law Subtype.val hg.finite (fun i => hc _ i.property)

#print axioms average
#print axioms retained
end ConcreteF.JointWindow
