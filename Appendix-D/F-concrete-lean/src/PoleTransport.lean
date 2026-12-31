import PoleMany
import PoleDensity

/-!
# Pole comparison on the product of positions and table indices

The single-pole and double-pole transports use a common motion for
all tests in the event being moved. All motions act on the full group.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.ManyPole

variable {k : Type*} [Field k] {T : Table k} {N : ℕ} {β : ℝ}
variable (s : Fin N → k) (D : ℕ → k → T.Point → Prop)

def transports (f : T.Point → ℝ) (ρ : ℝ) : Prop :=
  (∀ d ∈ indices s, ∀ e ∈ indices s, d ≠ e →
    ∀ d' ∈ indices s, ∀ e' ∈ indices s, d' ≠ e' →
      ∃ g : Posn k, rootNorm T (shift T g f - f) ≤ ρ/2 ∧
      ∀ n x, D (n+1) d x ∧ D (n+1) e x →
        D n d' (T.act g⁻¹ x) ∧ D n e' (T.act g⁻¹ x)) ∧
  ∀ i, ∃ g : Posn k, rootNorm T (shift T g f - f) ≤ ρ/2 ∧
    ∀ n < N, ∀ x, lone s D x → miss (rows s D n) (moved s D n) i (T.act g⁻¹ x)

theorem estimate (inj : Function.Injective s) (nz : ∀ i, s i ≠ 0)
    (bp : 0 < β) (b1 : β ≤ 1) (enough : 2 ≤ (N:ℝ)*error β)
    {f : T.Point → ℝ} (hf : FiniteVec T f) (norm : rootNorm T f ≤ 1)
    (moves : transports s D f (error β)) :
    weighted T f (lone s D) < β := by
  obtain ⟨U,supp⟩ := cover hf
  let F := fun n d i => D n d (row T U i)
  rw [on_rows supp]
  refine bound s F inj nz bp b1 enough (Row.density_nn T U f)
    (Row.density_sub T U supp norm) ?_ ?_
  · intro n _ d hd e he ne a ha b hb neq
    obtain ⟨g,dr,h⟩ := moves.1 d hd e he ne a ha b hb neq
    exact pull supp norm g dr (fun x => D (n+1) d x ∧ D (n+1) e x)
      (fun x => D n a x ∧ D n b x) (h n)
  · intro n lt i
    obtain ⟨g,dr,h⟩ := moves.2 i
    rw [add_comm]
    exact pull supp norm g dr (lone s D) (miss (rows s D n) (moved s D n) i) (h n lt)

#print axioms estimate
end ConcreteF.ManyPole
