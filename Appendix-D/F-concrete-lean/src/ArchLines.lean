import ArchTriangle

/-! Line tests for three labels and for the horizontal constants. -/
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

open RationalSections.LabelHeight (runs lin)
theorem line_rule {S : Finset R} {χ : R → Fin 4} (rule : LinesOn S χ)
    {x y z o d : R} (mx : x ∈ S) (my : y ∈ S) (mz : z ∈ S)
    (hx : runs o d x) (hy : runs o d y) (hz : runs o d z) :
    ¬tricolor (χ x) (χ y) (χ z) := by
  have mem : ∀ i : Fin 3, ![x,y,z] i ∈ S := by
    intro i; fin_cases i
    · exact mx
    · exact my
    exact mz
  have same : ∀ i : Fin 3, runs o d (![x,y,z] i) := by
    intro i; fin_cases i
    · exact hx
    · exact hy
    exact hz
  have h := Row.onRuns rule mem ⟨o,d,same⟩
  rw [show χ ∘ ![x,y,z] = ![χ x,χ y,χ z] by funext i; fin_cases i <;> rfl] at h
  exact fun t => h ((tricolor_iff _ _ _).mp t)

theorem no_three (core : Core T) {i : T.Active} (pos : 0 < T.wt i)
    (mc : C c ∈ opSet omegaK actionDepth) :
    ¬tricolor (T.colors i 0) (T.colors i 1) (T.colors i (C c)) :=
  line_rule (core.law.lines T.wt_nn i pos) (opSet_zero _ _) (opSet_one _ _) mc
    (o:=0) (d:=1) ⟨0,by simp⟩ ⟨1,by simp⟩ ⟨c,by simp⟩

theorem other_triangle (core : Core T) {i : T.Active} (pos : 0 < T.wt i)
    (on : childAt T x i) (mc : C c ∈ opSet omegaK actionDepth) (ok : T.colors i (C c) ≠ 0) :
    tricolor (T.colors i 0) (T.colors i (C c)) (T.colors i X) ∨
    tricolor (T.colors i (C c)) (T.colors i 1) (T.colors i X) := by
  have imp : ∀ a b c d, tricolor a b c → ¬tricolor a b d → d ≠ 0 →
      tricolor a d c ∨ tricolor d b c := by decide +kernel
  exact imp _ _ _ _ (Regular.cover_base _ _ _ on) (no_three core pos mc) ok

theorem axis_images (m : Ground) (u : Groundˣ) :
    rowOp (-m) m u 0 = C (m+u.val*(0-m)) ∧ rowOp (-m) m u 1 = C (m+u.val*(1-m)) ∧
      rowOp (-m) m u X = X := by
  have a := rowOp_lin (-m) m u 0 0
  have b := rowOp_lin (-m) m u 0 1
  have t := rowOp_lin (-m) m u 1 0
  simp [lin] at a b t
  simpa using And.intro a (And.intro b t)

#print axioms other_triangle
end ConcreteF.Windows.Arch

