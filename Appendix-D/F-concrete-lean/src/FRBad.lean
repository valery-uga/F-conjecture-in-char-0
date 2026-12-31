import FRBadCount
import FRMix

/-!
# A bad pair of directions forces many stars

Equation (6) of Note T on any finite commutative ring with a sufficiently
small fraction of nonunits. The variable h measures the lower proportions
on the lines and the fraction of mixed directions.
-/

noncomputable section
namespace ConcreteF.Final

variable {R I : Type*} [CommRing R] [Fintype R] [Fintype I]

theorem bad_bound (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) (χ : I → Coloring R)
    {h e : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hwQ : 2^16 * nonunitRate R ≤ h^10)
    (he : 0 ≤ e) (tests : ∀ x U V : Pt R, basis U V → ∀ l m r : R,
      mass w (fun j => star (χ j) x U V l m r) ≤ 8*e)
    (x u v : Pt R) (huv : basis u v) :
    mass w (fun j => bad (χ j) x u v h) ≤ 2^14 * (h^9)⁻¹ * e :=
  Star.bound_of_mixing (fun S T _ ph hs ht => mix_tail_prod S T ph hs ht)
    w hw χ hh h1 hwQ he tests x u v huv

#print axioms bad_bound
end ConcreteF.Final
