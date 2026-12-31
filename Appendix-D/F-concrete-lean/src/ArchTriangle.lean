import ArchRectangle

/-! A bounded nonnegative vector for the original triangle and its exact translates on the core. -/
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
variable {a e z h s₀ : ℚ}

open JointWindow (UnitVector Across)
open ConcreteF.TriEnergy.Tree (equalLaw equalLaw_law)
variable {L M N : ℕ} {F G : ℕ → T.Point → ℝ}

def tri (T : Table Ground) (i : T.Point) :=
  flag (i.1 ∈ expanded T ∧ tricolor (T.read i 0) (T.read i 1) (T.read i X))

def half (T : Table Ground) := (1/2 : ℝ) • tri T

theorem half_unit (core : Core T) : UnitVector T (half T) := by
  have fin (i : T.Point) (hi : i.1 ∉ expanded T) : tri T i = 0 :=
    flag_false (fun e => hi e.1)
  have h0 : member omegaK actionDepth 0 := by
    rw [←map_zero (C : Ground →+* R)]; exact memberC (by rw [map_zero]; exact opSet_zero _ _)
  have h1 : member omegaK actionDepth 1 := by
    rw [←map_one (C : Ground →+* R)]; exact memberC (by rw [map_one]; exact opSet_one _ _)
  have cap : sqNorm T (tri T) ≤ 2 := by
    rw [sqNorm_rows T _ _ fin]
    refine le_trans (le_of_eq ?_) (triangle_cap T core.tests core.expand h0 h1 (memberX _ _))
    apply Finset.sum_congr rfl
    intro i _
    have eq : tri T (i.1.val,i.2) =
        flag (tricolor (T.χ (expanded T) i 0) (T.χ (expanded T) i 1) (T.χ (expanded T) i X)) :=
      congrArg flag (propext (and_iff_right i.1.property))
    simp only [expanded] at eq ⊢
    rw [eq]
    unfold flag; split <;> norm_num
  refine ⟨(finiteVec_of_rows T _ _ fin).smul _,fun _ => mul_nonneg (by norm_num) (flag_nn _),?_,?_⟩
  · intro i
    change 1/2*tri T i ≤ (1:ℝ)
    unfold tri flag; split <;> norm_num
  rw [←rootNorm_sq] at cap
  rw [half,rootNorm_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  nlinarith only [cap]

theorem dilate_unit_vector (core : Core T) (m c z : Ground) :
    UnitVector T (dilate T m c z (half T)) := by
  have h := half_unit core
  rw [TriEnergy.dilate]
  split
  · exact ⟨finiteVec_zero T,le_rfl,fun _ => zero_le_one,(rootNorm_zero T).le.trans zero_le_one⟩
  exact ⟨h.finite.shift _,shift_nonneg T _ h.nn,fun _ => h.upper _,by rw [rootNorm_shift]; exact h.norm⟩

theorem shifted_hit (g : Posn Ground) (hg : small omegaK actionDepth g⁻¹)
    (i : T.Active) (h : tricolor (T.colors i (g 0)) (T.colors i (g 1)) (T.colors i (g X))) :
    shift T g (half T) (row T T.core i) = 1/2 := by
  change 1/2*tri T (T.act g⁻¹ (row T T.core i)) = (1:ℝ)/2
  rw [tri,flag_true,mul_one]
  refine ⟨Finset.mem_image₂.mpr ⟨g⁻¹,mem_pool.mpr hg,_,i.1.property,rfl⟩,?_⟩
  rw [T.read_pull,T.read_pull,T.read_pull]
  exact h

#print axioms half_unit
end ConcreteF.Windows.Arch

