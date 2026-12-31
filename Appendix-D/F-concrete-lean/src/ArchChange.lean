import ArchPrecision

/-! Prescribe color stability for every tested linear displacement, in each of the three coordinates. -/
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

open RationalSections.LabelHeight (lin)
def Call.good (a : Call T p m x n τ δ η) (ν : InfinitePlace Ground) (i : T.Active) :=
  eligible T p m i ∧ a.covered ν i

def observed (T : Table Ground) (A : T.Active → Prop) (c : Ground)
    (ν : InfinitePlace Ground) (w x j : ℕ) :=
  ∀ (k : Fin 3) (z : RatFunc Ground), z ∈ box (Face.star k) (Sum.inl ν) (jump (j+1410) x)
    ((Pack.reach x:ℝ)⁻¹/2) →
    mass T.wt (fun i => A i ∧ T.colors i (chartAt (baseShift c) k (X+z)) ≠
      T.colors i (chartAt (baseShift c) k X)) ≤ loss w

theorem Call.observe (a : Call T p (baseShift c) x (jump (j+1415) x)
      (commonLevel u) (45*loss u) (2*loss b))
    (core : Core T) (hu : primeP ≤ u) (low : matchAt u ≤ w)
    (early : jump 1100 w ≤ b) (bx : b ≤ x)
    (hc : C c ∈ opSet omegaK p) (px : p+17 ≤ x)
    (room : jump (j+1415) x ≤ actionDepth) (ν : InfinitePlace Ground) :
    observed T (a.good ν) c ν w x j := by
  have hw := hu.trans (((jump 600).grows _).trans low)
  have hb := hw.trans (((jump 1100).grows _).trans early)
  have ht : primeP ≤ accuracy w := hw.trans (((jump 1).grows _).trans ((jump 1000).grows _))
  obtain ⟨lev,one⟩ := level_cost hu low
  have nn := (pos (hw.trans ((jump 1).grows _))).trans_le lev
  obtain ⟨le,fee⟩ := precision hw early
  have paid := (jump_comp (by omega : 24 < j+1415) (by omega : j+1410 < j+1415)).trans room
  intro k z hz
  obtain ⟨sys,e⟩ := build_system (hb.trans bx) (chart_small (small_baseShift hc) px k)
    (raise_bound (a.family k) (mul_nonneg (by norm_num) (pos hb).le) fee)
  have pr := (Arch.observe sys core ht (le.trans bx) paid nn one (idx x ν) z hz).trans (price hw lev)
  rw [e] at pr
  exact (mass_mono T.wt_nn (fun i h => ⟨h.1.2 k,tri_at i h.1.1 k,h.2⟩)).trans pr

theorem linear_test (big : primeP ≤ x) (j : ℕ) (star : Bool) {a e : Ground}
    (ha : C a ∈ opSet omegaK (testCap j x+1)) (he : C e ∈ opSet omegaK (testCap j x+1))
    (na : placeNorm v a ≤ 2*loss (aperture x)) (ne : placeNorm v e ≤ 2*loss (aperture x)) :
    lin a e ∈ box star v (jump (j+1410) x) ((Pack.reach x:ℝ)⁻¹/2) := by
  have low := big.trans ((jump (j+1400)).grows _)
  have h : testCap j x + 1 ≤ jump (j+1410) x :=
    (Nat.add_le_add le_rfl (by decide : 1 ≤ 9)).trans
      ((SecondChart.plus_nine (p100 low)).trans
        ((P_le_jump 0 _).trans (jump_comp (by omega) (by omega))))
  exact mem_box.mpr ⟨0,a,e,by simp [lin,poly],fun _ => rfl,by rw [map_zero]; exact opSet_zero _ _,
    opSet_mono _ h ha,opSet_mono _ h he,by rw [map_zero]; positivity,
    na.trans (window big),ne.trans (window big)⟩

#print axioms Call.observe
end ConcreteF.Windows.Arch

