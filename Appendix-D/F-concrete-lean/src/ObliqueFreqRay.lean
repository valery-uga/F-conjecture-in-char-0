import ObliqueFreqMix

/-!
# Finite rays in the chart with endpoints 0 and X

The one fixed ray list contains the inverse images of 1 for every
bounded multiplier. Each positive shift tests the desired color on
the other endpoint and uses the negative tests off the line kX.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Signed (atCore multipliers)
open ConcreteF.JointWindow (UnitVector)
open ConcreteF.SecondChart (sec)
open ConcreteF.TwoCenter
open RatFunc (C X)
noncomputable section
namespace ConcreteF.ObliqueFreq

set_option maxHeartbeats 900000
set_option maxRecDepth 4200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {m : Posn Ground} {n d D N : ℕ}
    {h : Ground} {p : Paint} {s r : Groundˣ}

def names (T : Table Ground) (m : Posn Ground) (N : ℕ) (h : Ground) (p : Paint)
    (i : T.Active) :=
  p.val (T.colors i (m (C h*X))) = 1 ∧
  p.val (T.colors i (m 1)) = 3 ∧
  ∀ R ∈ Windows.plane N, (¬∃ q : Ground, R = C q*X) → p.val (T.colors i (m R)) ≠ 1

def marks (h : Ground) (n : ℕ) :=
  insert (C (1-h)*X) ((multipliers n).image fun r => dilation (C h*X) r⁻¹ 1)

theorem mult_at : s ∈ multipliers n ↔ C s.val ∈ opSet omegaK n := by
  rw [multipliers,Finset.mem_preimage,Signed.scalars,Finset.mem_preimage]

theorem line_depth (hh : h = 0 ∨ h = 1) (n : ℕ) : C h*X ∈ opSet omegaK n := by
  rcases hh with rfl|rfl
  · rw [map_zero,zero_mul]; exact opSet_zero _ _
  rw [map_one,one_mul]; exact opSet_X _ _

theorem scalar_depth (hh : h = 0 ∨ h = 1) (n : ℕ) : C h ∈ opSet omegaK n := by
  rcases hh with rfl|rfl
  · rw [map_zero]; exact opSet_zero _ _
  rw [map_one]; exact opSet_one _ _

theorem ray_label (h : Ground) (s : Groundˣ) :
    dilation (C h*X) s 1 = sec ((1-s.val)*h,s.val) := by
  simp only [dilation_apply,sec,lin,map_mul,map_sub,map_one]
  ring

theorem negative (hh : h = 0 ∨ h = 1) (ds : C s.val ∈ opSet omegaK n)
    (dr : C r.val ∈ opSet omegaK n) (room : n+4 ≤ N) :
    dilation (C h*X) (s*r⁻¹) 1 ∈ Windows.plane N ∧
    ¬∃ q : Ground, dilation (C h*X) (s*r⁻¹) 1 = C q*X := by
  rw [ray_label]
  have dep : C (s*r⁻¹).val ∈ opSet omegaK (n+2) := by
    rw [Units.val_mul,Units.val_inv_eq_inv_val,map_mul,map_inv₀]
    exact opSet_mul (opSet_mono _ (Nat.le_succ _) ds) (opSet_inv dr)
  constructor
  · apply Finset.mem_image_of_mem
    apply (Windows.mem_points _).mpr
    refine ⟨?_,opSet_mono _ (by omega) dep⟩
    dsimp only
    rw [map_mul,map_sub,map_one]
    exact opSet_mono _ room (opSet_mul (opSet_sub (opSet_one _ _) dep) (scalar_depth hh _))
  rintro ⟨q,eq⟩
  have t := Windows.Two.sec_injective (eq.trans (show C q*X = sec (q,0) by simp [sec,lin]))
  exact (s*r⁻¹).ne_zero (congrArg Prod.snd t)

theorem ray_mass (hh : h = 0 ∨ h = 1) (room : n+4 ≤ D)
    (test : T.tests omegaK D) (size : (T.expand omegaK D).card ≤ 2*T.core.card)
    (p : Paint) :
    sqNorm T (Star.window T (T.expand omegaK D) (C h*X) (marks h n) p) ≤ 2 := by
  have ho : 1-h = 0 ∨ 1-h = 1 := by rcases hh with rfl|rfl <;> simp
  rw [Star.window_mass,← mul_one (2:ℝ)]
  apply T.expanded_le _ (fun χ => Stars.lone (C h*X) (marks h n) (p.val ∘ χ))
    zero_le_one size
  intro g hg
  apply Stars.lone_bound (y := C (1-h)*X) (z := 1) (test g hg) T.nn p
  · refine Finset.insert_subset (line_depth hh _) (Finset.insert_subset (line_depth ho _) ?_)
    intro z hz
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    rw [dilation_apply,Units.val_inv_eq_inv_val,map_inv₀]
    exact opSet_mono _ (by omega : n+3 ≤ D) (opSet_add (line_depth hh _)
      (opSet_mul (opSet_inv (mult_at.mp hs)) (opSet_sub (opSet_one _ _) (line_depth hh _))))
  · refine ⟨0,1,one_ne_zero,?_⟩
    rintro ⟨z,hz⟩
    have sec' (w : Ground × Ground) : sec w ∈ sectionPlane (0:RatFunc Ground) 1 :=
      ⟨_,⟨w.1,w.2,rfl⟩,by simp [sec]⟩
    have axis (t : Ground) : C t*X ∈ sectionPlane (0:RatFunc Ground) 1 := by
      simpa [sec,lin] using sec' (t,0)
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact axis _
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact axis _
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hz
    change dilation (C h*X) s⁻¹ 1 ∈ sectionPlane (0:RatFunc Ground) 1
    rw [ray_label]
    exact sec' _
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact ⟨_,Finset.mem_insert_self ..,1,by simp⟩
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hz
  exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),_,dilation_apply _ _ _⟩

def half (T : Table Ground) (D n : ℕ) (h : Ground) (p : Paint) :=
  (1/2:ℝ) • Star.window T (T.expand omegaK D) (C h*X) (marks h n) p

theorem half_unit (hh : h = 0 ∨ h = 1) (room : n+4 ≤ D)
    (test : T.tests omegaK D) (size : (T.expand omegaK D).card ≤ 2*T.core.card)
    (p : Paint) : UnitVector T (half T D n h p) := by
  let W := Star.window T (T.expand omegaK D) (C h*X) (marks h n) p
  refine ⟨(Star.window_finite T _ _ _ _).smul _,?_,?_,?_⟩
  · intro i
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (flag_nn _)
  · intro i
    change 1/2 * W i ≤ 1
    exact (mul_le_mul_of_nonneg_left (show W i ≤ 1 from flag_le _) (by norm_num)).trans
      (by norm_num)
  apply Real.sqrt_le_iff.mpr
  refine ⟨zero_le_one,?_⟩
  rw [half,sqNorm_smul]
  linarith only [ray_mass hh room test size p]

#print axioms negative
#print axioms half_unit
end ConcreteF.ObliqueFreq
