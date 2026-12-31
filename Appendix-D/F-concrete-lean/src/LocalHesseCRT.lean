import LocalHesseDepth
import CRT

/-!
# The two-depth compatibility for actual prime-power quotients

The result allows different simultaneous representatives at each
depth. The compatibility required to compare the two tests follows
from the quotient maps to the first residue field.
-/
open scoped NumberField Classical
open NumberField RationalSections
open RationalSections.Localization (PrimeOf)
open ConcreteF.Final
noncomputable section
namespace ConcreteF.CRT

variable {k V : Type*} [Field k] [NumberField k]

theorem depthLink {P : PrimeOf k} {m m' : ℕ} [NeZero m] [NeZero m']
    {L : QuotientLift (𝓞 k) k (R P m)} {L' : QuotientLift (𝓞 k) k (R P m')}
    (same : L.emb = L'.emb) (r : L.red = red P m) (r' : L'.red = red P m') :
    L.DepthLink L' (projection P m) (projection P m') := by
  refine ⟨same, ?_, projection_unit P m'⟩
  intro x
  rw [r, r',projection_red,projection_red]

theorem joint_depthLink {P : V → PrimeOf k} {m m' : V → ℕ}
    [∀ v, NeZero (m v)] [∀ v, NeZero (m' v)]
    {G : QuotientLift (𝓞 k) k (∀ v, R (P v) (m v))}
    {G' : QuotientLift (𝓞 k) k (∀ v, R (P v) (m' v))}
    {L : ∀ v, QuotientLift (𝓞 k) k (R (P v) (m v))}
    {L' : ∀ v, QuotientLift (𝓞 k) k (R (P v) (m' v))}
    (emb : G.emb = G'.emb)
    (rd : G.red = reduction P m) (rd' : G'.red = reduction P m')
    (same : ∀ v, (L v).emb = G.emb) (r : ∀ v x, (L v).red x = G.red x v)
    (same' : ∀ v, (L' v).emb = G'.emb) (r' : ∀ v x, (L' v).red x = G'.red x v)
    (v : V) :
    (L v).DepthLink (L' v) (projection (P v) (m v)) (projection (P v) (m' v)) := by
  refine depthLink ((same v).trans (emb.trans (same' v).symm)) ?_ ?_
  · ext x
    rw [r,rd,reduction_apply]
  ext x
  rw [r',rd',reduction_apply]

theorem lift_depthLink [Fintype V] {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ k]
    {w : k} (hw : IsPrimitiveRoot w n)
    (P : V → PrimeOf k) (m m' : V → ℕ)
    [∀ v, NeZero (m v)] [∀ v, NeZero (m' v)] (v : V) :
    (localLift hw P m v).DepthLink (localLift hw P m' v)
      (projection (P v) (m v)) (projection (P v) (m' v)) :=
  depthLink rfl rfl rfl

#print axioms depthLink
#print axioms joint_depthLink
#print axioms lift_depthLink
end ConcreteF.CRT
