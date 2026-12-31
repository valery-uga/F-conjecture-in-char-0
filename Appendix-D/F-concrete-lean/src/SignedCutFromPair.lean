import SignedCutPack
import VecBasicProjection

/-! # Passing from the arithmetic estimates to the signed-family interface -/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Signed

variable {k S : Type*} [Field k] [Fintype S] (T : Table k)

def alone (j : S) : Cut S := fun i => decide (i=j)

theorem part_alone (c : S → T.Point → ℝ) (j : S) : part T c (alone j) = c j := by
  simp [part,alone]

structure PairOutput (b : T.Point → ℝ) (c : S → T.Point → ℝ) (t : ℝ) : Prop where
  fb : FiniteVec T b
  nb : 0 ≤ b
  bb : rootNorm T b ≤ 1
  fc : ∀ i, FiniteVec T (c i)
  err : sqNorm T (b - ∑ i, c i) ≤ 1422*t
  size : ∑ i, sqNorm T (c i) ≤ 1
  cuts : ∀ C, rootNorm T (part T c C) ≤ 1

structure PairMotion (c : S → T.Point → ℝ) (t : ℝ)
    (Y : Cut S → Finset (Posn k)) : Prop where
  cut : ∀ C, Moves T (part T c C) (Y C) (8*t)
  single : ∀ g : S → Posn k, (∀ i, g i ∈ insert 1 (Y (alone i))) →
    ∑ i, sqNorm T (shift T (g i) (c i) - c i) ≤ (8*t)^2

variable {b g : T.Point → ℝ} {c : S → T.Point → ℝ} {t ξ : ℝ}

theorem input_of_pair (a : PairOutput T b c t) (hg : FiniteVec T g) (ng : 0 ≤ g)
    (bg : rootNorm T g ≤ 1) (hx : 0 ≤ ξ) (ht : t ≤ ξ^2/4096) :
    Input T b g c ξ := by
  refine ⟨a.fb,hg,a.fc,a.nb,ng,a.bb,bg,Real.sqrt_le_iff.mpr ⟨hx,?_⟩,a.size,a.cuts⟩
  exact a.err.trans (by linarith only [ht,sq_nonneg ξ])

theorem normal_of_pair {Y : Cut S → Finset (Posn k)}
    (a : PairMotion T c t Y) (pt : 0 ≤ t) (ht : 8*t ≤ ξ) :
    Normalized T c ξ (fun i => Y (alone i)) Y := by
  refine ⟨?_,fun C x hy => (a.cut C x hy).trans ht⟩
  let D (i : S) := Y (alone i)
  let cost i g := rootNorm T (shift T g (c i) - c i)
  choose r mem high using fun i =>
    (insert 1 (D i)).exists_max_image (cost i) (Finset.insert_nonempty _ _)
  refine ⟨fun i => cost i (r i), ?_, fun i g h => high i g (Finset.mem_insert_of_mem h)⟩
  simp only [cost,rootNorm_sq]
  have ub := a.single r mem
  exact ub.trans (pow_le_pow_left₀ (by positivity) ht 2)

#print axioms input_of_pair
#print axioms normal_of_pair
end ConcreteF.TriEnergy.Signed
