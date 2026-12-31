import ObserveMeasured
import FluctuationTransfer
import FluctuationScarce

/-! The finite measure on the disjoint union of charts used by Note P. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {J : Type} [Fintype J]
    {C : J → Chart T} {U : Finset (Posn Ground)} {i N : ℕ} {s : Schedule N} {e : ℝ}

abbrev Rows (T : Table Ground) (J : Type) (U : Finset (Posn Ground)) := J × T.Rows U

def sampleAt (U : Finset (Posn Ground)) (X : J → T.Point → ℝ) (b : Rows T J U) :=
  X b.1 (row T U b.2)

def density (C : J → Chart T) (U : Finset (Posn Ground)) (b : Rows T J U) :=
  Row.density T U (C b.1).f b.2

def supported (C : J → Chart T) (U : Finset (Posn Ground)) :=
  ∀ j u, u.1 ∉ U → (C j).f u = 0

omit [Fintype J] in
theorem density_nn (C : J → Chart T) (U : Finset (Posn Ground)) (b : Rows T J U) :
    0 ≤ density C U b := Row.density_nn T U _ _

theorem density_total (h : supported C U) :
    ∑ b, density C U b = ∑ j, sqNorm T (C j).f := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sqNorm_rows T U _ (h j)]
  rfl

theorem density_read (h : supported C U) (W X : J → T.Point → ℝ) :
    wgt (density C U) (fun b => sampleAt U W b * sampleAt U X b) =
      ∑ j, read T (C j).f (W j) (X j) := by
  unfold wgt
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have z (u : T.Point) (hu : u.1 ∉ U) : ((C j).f * W j) u = 0 := by
    rw [Pi.mul_apply,h j u hu,zero_mul]
  rw [read,pair_of_rows T U z]
  unfold wgt
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [density,Row.density,sampleAt,Pi.mul_apply]
  ring

theorem density_squared (h : supported C U) (X Y : J → T.Point → ℝ) :
    wgt (density C U) (fun b => (sampleAt U X b - sampleAt U Y b)^2) =
      familySq T (fun _ => 1) ((fun j => (C j).f * X j) - (fun j => (C j).f * Y j)) := by
  simp only [wgt,familySq,one_mul,Pi.sub_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have z (u : T.Point) (hu : u.1 ∉ U) : ((C j).f * X j - (C j).f * Y j) u = 0 := by
    simp [h j u hu]
  rw [sqNorm_rows T U _ z]
  unfold wgt
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [density,Row.density,sampleAt,Pi.mul_apply,Pi.sub_apply,row]
  ring

#print axioms density_squared
end ConcreteF.Windows.Observe
