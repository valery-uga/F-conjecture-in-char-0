import MainTheorem

/-!
# The finite version of the label identities

A mass can have support on arbitrary extensions of the colorings of
the specified finite set. Only the tests inside that set have prescribed
weight. This definition imposes no invariance under a group.
-/
open Set MeasureTheory
open scoped Classical ENNReal
open RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF

variable {k : Type*} [Field k]

def CorrectOn (μ : Mass k) (S : Finset (RatFunc k)) : Prop :=
  ∀ t : Finset (RatFunc k), t ⊆ S → μ (anchor t) = ENNReal.ofReal (H t)

theorem CorrectOn.mono {μ : Mass k} {S S' : Finset (RatFunc k)} (h : CorrectOn μ S)
    (sub : S' ⊆ S) : CorrectOn μ S' :=
  fun t ht => h t (ht.trans sub)

theorem CorrectOn.real {μ : Mass k} {S : Finset (RatFunc k)} (h : CorrectOn μ S)
    {t : Finset (RatFunc k)} (ht : t ⊆ S) :
    μ.real (anchor t) = H t := by
  rw [Measure.real_def, h _ ht, ENNReal.toReal_ofReal]
  exact Nat.cast_nonneg _

end ConcreteF
