import GroupCombine

/-! Recover the separate translation coefficients from a bound on the
entire rational function, using second finite differences. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions
open RationalSections.LabelHeight (sub sub_const sub_var)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {a b c : Ground} {d : ℕ}

theorem extract (h : poly a b c ∈ opSet omegaK d) :
    C a ∈ opSet omegaK (d+16) ∧ C b ∈ opSet omegaK (d+16) ∧ C c ∈ opSet omegaK (d+16) := by
  let p := poly a b c
  let q := sub 1 (1:Ground) p
  let r := sub 1 (-1:Ground) p
  have ha : (q+r-(p+p))/(1+1) = C a := by
    simp only [q,r,p,poly,map_add,map_mul,map_pow,sub_const,sub_var,Units.val_one,map_one,map_neg]
    ring
  have hb : (q-r)/(1+1)-(C a+C a)*X = C b := by
    simp only [q,r,p,poly,map_add,map_mul,map_pow,sub_const,sub_var,Units.val_one,map_one,map_neg]
    ring
  have hc : p-C a*X^2-C b*X = C c := by unfold p poly; ring
  have one : C (1:Ground) ∈ opSet omegaK 1 := by rw [map_one]; exact opSet_one _ _
  have u : C (1:Groundˣ).val ∈ opSet omegaK 1 := one
  have l : q ∈ opSet omegaK (d+3) :=
    opSet_mono _ (by omega : 1+d+2 ≤ d+3) (sub_mem u one h)
  have z : r ∈ opSet omegaK (d+3) :=
    opSet_mono _ (by omega : 1+d+2 ≤ d+3)
      (sub_mem u (by rw [map_neg,map_one]; exact opSet_neg (opSet_one _ 0)) h)
  have two : (1+1:RatFunc Ground) ∈ opSet omegaK (d+4) :=
    opSet_add (opSet_one _ _) (opSet_one _ _)
  have i : C a ∈ opSet omegaK (d+6) := by
    rw [←ha]
    exact opSet_div (opSet_sub (opSet_add l z) (opSet_mono _ (by omega) (opSet_add h h)))
      (opSet_mono _ (by omega) two)
  have j : C b ∈ opSet omegaK (d+9) := by
    rw [←hb]
    exact opSet_sub (opSet_mono _ (by omega) (opSet_div (opSet_sub l z) two))
      (opSet_mul (opSet_add i i) (opSet_X _ _))
  refine ⟨opSet_mono _ (by omega) i,opSet_mono _ (by omega) j,?_⟩
  rw [←hc,pow_two]
  have f := opSet_mul i (opSet_mul (opSet_X _ (d+5)) (opSet_X _ _))
  exact opSet_mono _ (by omega : d+11 ≤ d+16) (opSet_sub
    (opSet_mono _ (by omega) (opSet_sub (opSet_mono _ (by omega) h) f)) (opSet_mul j (opSet_X _ _)))

#print axioms extract
end ConcreteF.Windows.Observe
