import FRMomSample

/-!
# The three estimates of Note T, §5

Theorems mom_triple, mom_small and mom_line give (2), (3), and (4),
respectively, prior to summing the input bounds over the places.
-/
open scoped BigOperators Classical
noncomputable section
namespace ConcreteF.Final

private def triNat (x y z : Fin 4) : ℕ :=
  if (∃ j, ![x,y,z] j = 1) ∧ (∃ j, ![x,y,z] j = 2) ∧ (∃ j, ![x,y,z] j = 3)
  then 1 else 0

/-- Three independent points see the active colors in six orders.
This integer table includes coincidences among the three readings. -/
private theorem tri_table : ∀ x y z : Fin 4,
    triNat x y z =
      (if x=1 ∧ y=2 ∧ z=3 then 1 else 0) +
      (if x=1 ∧ y=3 ∧ z=2 then 1 else 0) +
      (if x=2 ∧ y=1 ∧ z=3 then 1 else 0) +
      (if x=2 ∧ y=3 ∧ z=1 then 1 else 0) +
      (if x=3 ∧ y=1 ∧ z=2 then 1 else 0) +
      (if x=3 ∧ y=2 ∧ z=1 then 1 else 0) := by decide +kernel

private theorem cast_flag (P : Prop) [Decidable P] :
    ((if P then 1 else 0 : ℕ) : ℝ) = flag P := by
  by_cases h : P <;> simp [h]

private theorem tri_expand {A : Type*} (c : A → Fin 4) (x y z : A) :
    flag (allActive (c ∘ ![x,y,z])) =
      flag (c x=1 ∧ c y=2 ∧ c z=3) +
      flag (c x=1 ∧ c y=3 ∧ c z=2) +
      flag (c x=2 ∧ c y=1 ∧ c z=3) +
      flag (c x=2 ∧ c y=3 ∧ c z=1) +
      flag (c x=3 ∧ c y=1 ∧ c z=2) +
      flag (c x=3 ∧ c y=2 ∧ c z=1) := by
  have e : c ∘ ![x,y,z] = ![c x, c y, c z] := by
    funext j
    fin_cases j <;> rfl
  rw [e]
  have a := congrArg (fun n : ℕ => (n:ℝ)) (tri_table (c x) (c y) (c z))
  simp only [triNat, Nat.cast_add, cast_flag] at a
  exact a

theorem mom_triple_average {A : Type*} [Fintype A] (c : A → Fin 4) :
    (𝔼 x, 𝔼 y, 𝔼 z, flag (allActive (c ∘ ![x,y,z]))) =
      6 * (prob (fun x => c x = 1) * prob (fun y => c y = 2) * prob (fun z => c z = 3)) := by
  simp only [tri_expand, Finset.expect_add_distrib, mom_prod]
  ring

variable {I R : Type*} [Fintype I] [CommRing R] [Fintype R]
    (w : I → ℝ) (χ : I → Coloring R)

/-- Note T, §5 (2). No uniform total weight bound is necessary. -/
theorem mom_triple {T3 : ℝ}
    (h : ∀ f : Fin 3 → Pt R, mass w (fun i => allActive (χ i ∘ f)) ≤ T3) :
    wgt w (fun i => area (χ i) 1 * area (χ i) 2 * area (χ i) 3) ≤ T3 / 6 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 6), mul_comm, ← mul_wgt]
  have e := mom_swap w (fun (x y z : Pt R) i => flag (allActive (χ i ∘ ![x,y,z])))
  simp only [mom_triple_average] at e
  refine le_trans e.symm.le ?_
  exact Finset.expect_le Finset.univ_nonempty fun x _ =>
    Finset.expect_le Finset.univ_nonempty fun y _ =>
      Finset.expect_le Finset.univ_nonempty fun z _ => h ![x,y,z]

#print axioms mom_triple_average
#print axioms mom_triple
#print axioms mom_small
#print axioms mom_line
end ConcreteF.Final
