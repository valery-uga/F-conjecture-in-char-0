import ObserveCompare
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

namespace Profiles
variable (p : Profiles C s i e)

variable {A : Type} [Fintype A] {m n : ℕ}

def av (C : J → Chart T) (U : Finset (Posn Ground)) (μ : A → ℝ)
    (x : J → Slot) (l : J → A → RatFunc Ground) (b : Rows T J U) :=
  wgt μ (fun a => flag (event C U x (fun k => l k a) b))

theorem mean_rows (supp : supported C U) (norm : ∑ j, sqNorm T (C j).f ≤ 1)
    (he : 0 ≤ e) (one : e ≤ 1) (hm : m ≤ s.B (i+1)) (hn : n ≤ s.B (i+1))
    (samples : 12 ≤ e*m) (powers : 36*(m:ℝ)^3 ≤ e*(n+1:ℝ))
    {μ : A → ℝ} (law : IsLaw μ) {D L : ℝ} (limit : ∀ a, μ a ≤ D) (hd : 0 ≤ D)
    (cost : Real.sqrt D + 7 * Real.sqrt e ≤ L)
    (x : J → Slot) (l : J → A → RatFunc Ground)
    (small : ∀ j a, l j a ∈ (C j).tests s i)
    (general : ∀ j a b, a ≠ b →
      General (C j).linear (C j).starred (s.request i) (l j b - l j a)) :
    wgt (density C U) (fun b => (av C U μ x l b - p.freq U x b)^2) ≤ L^2 := by
  let X := fun j => avgShift T μ (fun a => (C j).action (l j a)) ((C j).indicator (x j))
  have eq : av C U μ x l = sampleAt U X := by
    funext b
    exact wgt_congr _ fun a => (event_shift x (fun k => l k a) b).symm
  rw [eq,freq,density_squared supp,←familyNorm_sq T _ (fun _ => zero_le_one)]
  exact pow_le_pow_left₀ (familyNorm_nn _ _ _)
    ((p.measured he one norm hm hn samples powers law limit hd x l small general).trans cost) _

#print axioms mean_rows
end Profiles
end ConcreteF.Windows.Observe
