import MoveVertexRayInput
import RayLawDefs
import RayCountHits

/-! The broadened row and its independent scalar in Note D, Section 6. -/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.MoveVertex (ray)
open ConcreteF.RayLaw (Law)
open ConcreteF.Windows.Two (anchored noReturn canonicalEvent inChart)
noncomputable section
namespace ConcreteF.RayInitial

abbrev Rows (T : Table Ground) (b : ℕ) (H : Law Ground) :=
  T.Rows (T.expand omegaK b) × ↥H.support

abbrev weight (T : Table Ground) (b : ℕ) (H : Law Ground) :=
  RayCount.joint (T.W (T.expand omegaK b)) H.p

abbrev read (T : Table Ground) (b : ℕ) (H : Law Ground) (p : Paint)
    (j : Rows T b H) := p.val ∘ T.χ (T.expand omegaK b) j.1

theorem weight_nn (T : Table Ground) (b : ℕ) (H : Law Ground)
    (j : Rows T b H) : 0 ≤ weight T b H j :=
  RayCount.joint_nn _ _ (T.W_nn _) H.law.nn j

abbrev Scan := RatFunc Ground → Fin 4

def clearOn (I A : Finset Ground) (χ : Scan) :=
  ∀ i ∈ I, ∀ a ∈ A, χ (ray i a) ≠ 1

def loaded (I A : Finset Ground) (a b c d h : Ground) (χ : Scan) :=
  anchored (h*a) (h*b) (h*c) (h*d) χ ∧ clearOn I A χ

def Euv (A : Finset Ground) (u v : Ground) (χ : Scan) :=
  χ 0 = 1 ∧ clearOn {u,v} A χ ∧
   (∃ t ∈ A, χ (ray u t) = 2) ∧ (∃ t ∈ A, χ (ray v t) = 3)

def Loaded (T : Table Ground) (b : ℕ) (H : Law Ground) (p : Paint)
    (I A : Finset Ground) (a a' c c' : Ground) (i : Rows T b H) :=
  loaded I A a a' c c' i.2.val (read T b H p i)

def admitted (I A : Finset Ground) (H : Law Ground) (a c : Ground) :=
  0 ∈ I ∧ 1 ∈ I ∧ ∀ h ∈ H.support, h*a ∈ A ∧ h*c ∈ A

theorem loaded_mem {I A : Finset Ground} {a b c d : Ground}
    {H : Law Ground} {χ : Scan} (inc : admitted I A H a c) (h : ↥H.support)
    (e : loaded I A a b c d h.val χ) : Euv A 0 1 χ := by
  have pair := inc.2.2 h.val h.property
  refine ⟨e.1.1,?_,⟨_,pair.1,e.1.2.1⟩,⟨_,pair.2,e.1.2.2.2.1⟩⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact e.2 _ inc.1
  · exact e.2 _ inc.2.1

#print axioms loaded_mem
end ConcreteF.RayInitial
