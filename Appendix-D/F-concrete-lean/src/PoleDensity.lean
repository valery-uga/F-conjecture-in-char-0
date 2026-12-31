import StarsProfileSelect
import VecClipRaw

/-!
# Motion of pole tests under a nearly invariant finite vector

The event on the right is evaluated on the whole position group.
The support of the vector need not be invariant. Restriction to the
original core is performed only after estimating the weighted mass.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.ManyPole

variable {k : Type*} [Field k] {T : Table k} {U : Finset (Posn k)}
variable {f : T.Point → ℝ} {ρ τ : ℝ}

theorem cover (hf : FiniteVec T f) :
    ∃ U : Finset (Posn k), ∀ x, x.1 ∉ U → f x = 0 := by
  refine ⟨(hf.finite.image Prod.fst).toFinset,?_⟩
  intro x out
  by_contra ne
  exact out (((hf.finite.image Prod.fst).mem_toFinset).mpr ⟨x,ne,rfl⟩)

def weighted (T : Table k) (f : T.Point → ℝ) (P : T.Point → Prop) :=
  pair T f (f * (fun x => flag (P x)))

theorem on_rows (supp : ∀ x, x.1 ∉ U → f x = 0) (P : T.Point → Prop) :
    weighted T f P = mass (Row.density T U f) (fun i => P (row T U i)) := by
  rw [weighted,pair_of_rows T U supp]
  unfold wgt mass Row.density
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply]
  ring

theorem pull (supp : ∀ x, x.1 ∉ U → f x = 0) (norm : rootNorm T f ≤ 1)
    (g : Posn k) (dr : rootNorm T (shift T g f - f) ≤ ρ/2)
    (P Q : T.Point → Prop) (incl : ∀ x, P x → Q (T.act g⁻¹ x)) :
    mass (Row.density T U f) (fun i => P (row T U i)) ≤
    mass (Row.density T U f) (fun i => Q (row T U i)) + ρ := by
  let R := fun x => Q (T.act g⁻¹ x)
  have a := mass_mono (Row.density_nn T U f) (P := fun i => P (row T U i))
    (Q := fun i => R (row T U i)) (fun i => incl (row T U i))
  apply a.trans
  rw [← on_rows supp R, ← on_rows supp Q]
  let F := fun x => flag (Q x)
  have hf := finiteVec_of_rows T U _ supp
  have change := tv_drift_pair T hf norm g dr F (fun _ =>
    (abs_of_nonneg (flag_nn _)).trans_le (flag_le _))
  rw [mul_sub,pair_sub_right T f (hf.mul_right _) (hf.mul_right _),
    show 2*(ρ/2) = ρ by ring] at change
  change pair T f (f*shift T g F) ≤ pair T f (f*F) + ρ
  rw [add_comm, ← sub_le_iff_le_add]
  exact (le_abs_self _).trans change

theorem restrict_high (hf : FiniteVec T f) (nf : 0 ≤ f) (P : T.Point → Prop) (hp : 0 < τ) :
    mass T.wt (fun i => P (row T T.core i) ∧ τ ≤ f (row T T.core i)) * τ^2 ≤
      weighted T f P := by
  refine core_level_pair T hf nf (fun x => mul_nonneg (nf x) (flag_nn _)) _ ?_
  intro i h
  rw [flag_true h.1,mul_one,← sq]
  exact pow_le_pow_left₀ hp.le h.2 2

#print axioms pull
#print axioms restrict_high
end ConcreteF.ManyPole
