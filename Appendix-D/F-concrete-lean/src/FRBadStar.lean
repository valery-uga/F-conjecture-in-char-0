import FRBadAlg

/-!
# Reading a successful draw as the forbidden star
-/

open scoped Classical
noncomputable section
namespace ConcreteF.Final.Star
open Ring (inverse)
variable {R : Type*} [CommRing R]

/-- The set of inverse parameters at a prescribed color on a line. -/
def ray (χ : Coloring R) (x u : Pt R) (c : Fin 4) (s : R) :=
  IsUnit s ∧ χ (linePt x u (inverse s)) = c

/-- The two colors along the first line, and the required colors
along the directions i and i-t. The variable t is minus ℓ in Note T. -/
def four (χ : Coloring R) (x u v : Pt R) (i : R) (a : Quad R) :=
  IsUnit (t a) ∧ ray χ x (v + (i-t a) • u) 3 (s a) ∧
  (ray χ x u 2 (p a) ∧ ray χ x (v+i•u) 3 (m a)) ∧
  (ray χ x u 0 (r a) ∧ ray χ x (v+i•u) 3 (n a))

def extra (χ : Coloring R) (x u v : Pt R) (i : R) (a : Quad R) (w : R) :=
  χ (linePt x u w) = 2 ∧ χ (linePt x (v+i•u) (tau a + rho a*w)) = 0

def hit (χ : Coloring R) (x u v : Pt R) (i : R) (a : Quad R) (w : R) :=
  χ x = 1 ∧ four χ x u v i a ∧ extra χ x u v i a w

variable {χ : Coloring R} {x u v : Pt R} {i : R} {a : Quad R} {w : R}

theorem domain_of_four (h : four χ x u v i a) : Domain a :=
  ⟨h.2.1.1, h.1, h.2.2.1.1.1, h.2.2.2.1.1, h.2.2.1.2.1, h.2.2.2.2.1⟩

theorem hit_star (h : hit χ x u v i a w) :
    star χ x (sig a • u) (tau a • (v+i•u)) (la a) (mu a) (w*inverse (sig a)) := by
  have ha := domain_of_four h.2.1
  obtain ⟨hx, ⟨_,hs, ⟨hp,hm⟩, hr, hn⟩, hc, hd⟩ := h
  have eqw : w * inverse (sig a) * sig a = w := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ ha.sigU, mul_one]
  rw [star, ha.mixed]
  simp only [linePt, ← mul_smul, ha.la_sig, ha.mu_sig, eqw, ha.la_tau,
    ha.mu_tau, ha.coeff_w]
  exact ⟨hx, hp.2, hr.2, hc, hm.2, hn.2, hd, hs.2⟩

#print axioms hit_star
end ConcreteF.Final.Star
