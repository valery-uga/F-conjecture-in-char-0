import VecTreeSelectPower
import VecTreeTwo
import SpectralRequests

/-!
# Simultaneous movement at the selected amplitude level

The arithmetic progressions use 3N levels, where N is rounded up.
A stage controls all signs and all powers of each listed generator
through the largest needed radial exponent. This suffices both for
the ratio experiments and for the tests retained after the gap.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Tree
variable {k S U J : Type*} [Field k] [Fintype S] [Fintype U]
    {T : Table k} {t : ℝ} {o : Offer kˣ J}

def unitRate (S : Type*) [Fintype S] (t : ℝ) := t / (100 * (Fintype.card S:ℝ)^2)

structure Lengths (S : Type*) [Fintype S] (t : ℝ) where
  N : ℕ
  npos : 0 < N
  ties : 4 * (Fintype.card S:ℝ) ≤ N*t
  stages : ℕ
  stages_pos : 0 < stages
  many : 2 * (Fintype.card S:ℝ) ≤ stages * (unitRate S t)^2
  radial : ℕ → ℕ
  lengths : ℕ → ℕ
  positive : ∀ n, 0 < lengths n
  long : ∀ j < stages, 2 * ((1 + radial j * (3*N) : ℕ) : ℝ) ≤
    unitRate S t * lengths (j+1)

theorem unitRate_pos (S : Type*) [Fintype S] [Nonempty S] (ht : 0 < t) :
    0 < unitRate S t := by unfold unitRate; positivity

theorem unitRate_cost (S : Type*) [Fintype S] [Nonempty S] (ht : 0 < t) :
    (Fintype.card S:ℝ) * (9*unitRate S t) ≤ 3*t := by
  have h : 1 ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
  unfold unitRate
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have b := mul_le_mul_of_nonneg_left (show 9*(Fintype.card S : ℝ) ≤ 300*(Fintype.card S : ℝ)^2
    by nlinarith only [h]) ht.le
  linarith only [b]

theorem extra_drift (D : kˣ →* Posn k) {y : T.Point → ℝ}
    (hy : FiniteVec T y) {u : ℝ} (hu : 0 ≤ u) (sign r : kˣ)
    {M N : ℕ} (a h c : Fin (3*N))
    (hs : rootNorm T (shift T (D sign) y - y) ≤ 3*u)
    (hr : ∀ i : Fin (3*N), rootNorm T (shift T (D (r ^ (M*i.val))) y - y) ≤ 3*u) :
    rootNorm T (shift T (D (extra sign r M a h c)) y - y) ≤ 9*u := by
  have inv (x : kˣ) : rootNorm T (shift T (D x⁻¹) y - y) =
      rootNorm T (shift T (D x) y - y) := by rw [map_inv,rootNorm_inv_sub]
  have two (i j : Fin (3*N)) :
      rootNorm T (shift T (D (r^(M*i.val) * (r^(M*j.val))⁻¹)) y - y) ≤ 6*u := by
    refine (shift_combine D hy _ _).trans ?_
    rw [inv]
    linarith only [hr i,hr j]
  unfold extra
  split
  · split
    · exact (two _ _).trans (by linarith only [hu])
    refine (shift_combine D hy _ _).trans ?_
    rw [inv]
    linarith only [two h a,hs]
  refine (shift_combine D hy _ _).trans ?_
  linarith only [two a c,hs]

def generators (g : S → U → kˣ) (v : S) := Finset.univ.image (g v)

namespace Lengths
variable (p : Lengths S t)

def q (U : Type*) [Fintype U] (n : ℕ) (_v : S) := ampLaw U p.lengths (n+1)
def x (g : S → U → kˣ) (n : ℕ) (v : S) := ampWord (g v) p.lengths (n+1)

theorem law (U : Type*) [Fintype U] (n : ℕ) (v : S) :
    IsLaw (p.q U n v) := ampLaw_law U p.positive _

variable [Nonempty S]

theorem selected {z : k} {d : ℕ} (test : T.tests z d) (ht : 0 < t)
    (a : PairMinima T o t) (g : S → U → kˣ) (sign r : S → U) :
    ∃ j < p.stages,
      Port T a.b (p.q U j) (p.x g j) (generators g) t ∧
      offsetDrift T a.b (p.q U j) (p.x g j) (fun v => g v (sign v))
        (fun v => g v (r v)) (p.radial j) p.N (9*unitRate S t) := by
  have u := unitRate_pos S ht
  have hb := a.b_finite (fun _ => finiteVec_indicator T (baseEvent T))
  have size (i : Fin 2) := (horizontal_outputs test ht.le a i).2.2.1
  obtain ⟨j,hj,h⟩ := select_power (pairAction k) g p.positive hb size u
    p.stages_pos p.many (fun j => 1+p.radial j*(3*p.N)) p.long
  refine ⟨j,hj,?_,?_⟩
  · intro v m hm i
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hm
    have b := h v r i 1 (by simp)
    simp only [pow_one] at b
    exact b.trans (show 3*unitRate S t ≤ 5*unitRate S t by linarith only [u])
  intro i v a₀ b₀ c₀
  have s := h v (sign v) i 1 (by simp)
  simp only [pow_one] at s
  refine extra_drift (pairAction k i) (apply_finite _ _ _ (hb i)) u.le
    (g v (sign v)) (g v (r v)) (M := p.radial j) a₀ b₀ c₀ s ?_
  intro b
  exact h v (r v) i _ ((Nat.mul_le_mul_left _ b.isLt.le).trans (Nat.le_add_left _ _))

end Lengths

#print axioms extra_drift
#print axioms unitRate_cost
#print axioms Lengths.selected
end ConcreteF.TriEnergy.Tree
