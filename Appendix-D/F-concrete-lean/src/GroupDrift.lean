import GroupFactor

/-! Conjugation of the polynomial translation group. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.LabelHeight (sub sub_const sub_var)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.JointWindow (Layers)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (clipSize)
open LinearChild (loss)
open ExplicitCurve (E)
variable {I : Type} {Y : I → Finset (Posn Ground)} {D : I → AllPlaces Ground}
variable {d : ℕ} {R : Ground → Posn Ground}
open ConcreteF.SecondChart
open ConcreteF.TwoCenter (dilation dilation_apply)
open Regular (parentRow)
open RationalSections.LabelHeight (sub_comp)
variable {y z : Pt Ground} {v : AllPlaces Ground} {ρ : ℝ} {g : Posn Ground}
variable {ε M : ℝ} {n : ℕ}
variable {T : Table Ground} {f : T.Point → ℝ} {δ : ℝ}

theorem drift_mul (hf : FiniteVec T f) (a b : Posn Ground) :
    rootNorm T (TriEnergy.shift T (a*b) f - f) ≤
      rootNorm T (TriEnergy.shift T a f - f) + rootNorm T (TriEnergy.shift T b f - f) := by
  rw [shift_mul,add_comm]
  have h := rootNorm_triangle T ((hf.shift b).shift a) (hf.shift a) hf
  rwa [rootNorm_shift_sub] at h

theorem drift_four (hf : FiniteVec T f) {S : Finset (Posn Ground)}
    (dr : Signed.Moves T f S δ)
    (eq : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ e ∈ S, g = a * (b*c*e)) :
    rootNorm T (TriEnergy.shift T g f - f) ≤ 4*δ := by
  obtain ⟨a,ha,b,hb,c,hc,e,he,rfl⟩ := eq
  refine (drift_mul hf _ _).trans ((add_le_add (dr a ha)
    ((drift_mul hf _ _).trans (add_le_add ((drift_mul hf _ _).trans
      (add_le_add (dr b hb) (dr c hc))) (dr e he)))).trans_eq ?_)
  ring

def tests (linear star : Bool) (v : AllPlaces Ground) (d : ℕ) (ρ : ℝ) :=
  (pool omegaK d).filter (ChartMotion (placeNorm v) ρ linear star)

theorem test_mem {linear star : Bool} :
    g ∈ tests linear star v d ρ ↔ small omegaK d g ∧ ChartMotion (placeNorm v) ρ linear star g := by
  rw [tests,Finset.mem_filter,mem_pool]

theorem family_four [Fintype I] {f : I → T.Point → ℝ} {Z : I → Finset (Posn Ground)}
    (a : Family T f Y δ)
    (fac : ∀ i, ∀ g ∈ Z i, ∃ a ∈ Y i, ∃ b ∈ Y i, ∃ c ∈ Y i, ∃ e ∈ Y i, g = a * (b*c*e)) :
    Family T f Z (4*δ) := by
  obtain ⟨l,h,d⟩ := a.motion
  refine ⟨a.finite,a.pos,a.size,fun i => 4*l i,?_,fun i g hg => drift_four (a.finite i) (d i) (fac i g hg)⟩
  simp only [mul_pow,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem group_family [Fintype I] {f : I → T.Point → ℝ}
    (a : Family T f (fun i => allOps y z (D i) n ρ) δ)
    (hy : Bdd omegaK d y) (hm : C (sideM y z) ∈ opSet omegaK d)
    (lo : ε ≤ 1/2) (dep : d+d+22 ≤ n)
    (h1 : ∀ i, placeNorm (D i) y.1 ≤ M) (h2 : ∀ i, placeNorm (D i) y.2 ≤ M)
    (h3 : ∀ i, placeNorm (D i) (sideM y z) ≤ M) (price : ε*(3+3*M) ≤ ρ) :
    Family T f (fun i => tests false false (D i) d ε) (4*δ) := by
  refine family_four a ?_
  intro i g hg
  obtain ⟨sm,test⟩ := test_mem.mp hg
  exact factor_all sm test hy hm lo dep (h1 i) (h2 i) (h3 i) price

#print axioms group_family
end ConcreteF.Windows.Observe
