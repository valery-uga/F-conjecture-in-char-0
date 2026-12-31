import ObserveCoverage
/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy
variable {N : ℕ}
variable {T : Table Ground} {g : Posn Ground} {f : T.Point → ℝ} {δ : ℝ}
open ConcreteF.CRT.Lattice
variable {B : ℕ}

def transverse (X H : RatFunc Ground) := H ≠ 0 ∧ ∀ c : Ground, X ≠ C c * H

theorem one_bad {X H : RatFunc Ground} (tr : transverse X H) (w : RatFunc Ground) :
    ∃ e : Ground, ∀ t : Ground, t ≠ e → ∀ k : Ground, X ≠ C k * (H+C t*w) := by
  by_cases bad : ∃ t k : Ground, X = C k * (H+C t*w)
  · obtain ⟨a,b,eq⟩ := bad
    have xn : X ≠ 0 := fun e => tr.2 0 (by simp [e])
    have bn : b ≠ 0 := fun e => xn (by simpa [e] using eq)
    refine ⟨a,?_⟩
    intro t ne k ht
    have kn : k ≠ 0 := fun e => xn (by simpa [e] using ht)
    have l : H + C a*w = (C b)⁻¹*X := by
      rw [eq,inv_mul_cancel_left₀ ((map_ne_zero _).mpr bn)]
    have r : H + C t*w = (C k)⁻¹*X := by
      rw [ht,inv_mul_cancel_left₀ ((map_ne_zero _).mpr kn)]
    let d := (t*b⁻¹-a*k⁻¹)/(t-a)
    have h : H = C d * X := by
      unfold d
      rw [map_div₀,map_sub,map_mul,map_mul,map_inv₀,map_inv₀,div_mul_eq_mul_div,
        eq_div_iff ((map_ne_zero _).mpr (sub_ne_zero.mpr ne)),map_sub]
      linear_combination C t*l - C a*r
    have dn : d ≠ 0 := fun e => tr.1 (by simpa [e] using h)
    exact tr.2 d⁻¹ (by rw [h,map_inv₀,inv_mul_cancel_left₀ ((map_ne_zero _).mpr dn)])
  exact ⟨0,fun t _ k e => bad ⟨t,k,e⟩⟩

#print axioms one_bad
end ConcreteF.Windows.Observe
