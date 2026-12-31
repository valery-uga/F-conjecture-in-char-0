import LocalEightTransfer
import FRBad

/-!
# The bad estimate using lifts of finite quotients

Only the original characteristic-zero color tests on depth d+2 and
movement of observed colors through depth d+5 are required.
-/
open scoped Classical
open RationalSections.Compactness
noncomputable section
namespace ConcreteF.Final.QuotientLift

variable {O k R I : Type*} [CommRing O] [Field k] [CommRing R] [Nontrivial R]
  [Fintype R] [Fintype I] {L : QuotientLift O k R} {w : k} {d : ℕ}

theorem bad_bound (hl : L.SmallLifts w d) {wt : I → ℝ} (hw : ∀ i, 0 ≤ wt i)
    {χ : I → RatFunc k → Fin 4} {e h : ℝ} (move : L.Movement w (d+5) wt χ e)
    (ex : ∀ i, 0 < wt i → ExcludesOn (opSet w (d+2)) (χ i)) (p : Paint)
    (hh : 0 < h) (h1 : h ≤ 1) (hwQ : 2^16 * nonunitRate R ≤ h^10)
    (he : 0 ≤ e) (x u v : Pt R) (huv : basis u v) :
    mass wt (fun i => bad (p.val ∘ L.colors (χ i)) x u v h) ≤ 2^14 * (h^9)⁻¹ * e :=
  ConcreteF.Final.bad_bound wt hw (fun i => p.val ∘ L.colors (χ i)) hh h1 hwQ he
    (star_bound hl hw move ex p) x u v huv

#print axioms bad_bound
end ConcreteF.Final.QuotientLift
