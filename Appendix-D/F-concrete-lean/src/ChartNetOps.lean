import ChartNetDefs

/-!
# Uniform depth of the finite nets and their relative coordinates

The lift depth and triangle-coordinate depth can both be enlarged to
a common integer n. Even when the lifts were fixed before the triangle
was chosen, the bounds below apply to every possible choice.
-/

open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.SecondChart

variable {k O R : Type*} [Field k] [CommRing O] [CommRing R]
variable {x y z r : Pt k} {w : k} {n : ℕ} {L : QuotientLift O k R}

def ABdd (w : k) (n : ℕ) (p : AData k) :=
  Bdd w n p.1 ∧ RatFunc.C p.2.1 ∈ opSet w n ∧ RatFunc.C p.2.2 ∈ opSet w n

theorem dData_bdd (l : L.SmallLifts w n) (i : DIndex R) :
    Bdd w n (dData L i) := ⟨l i.1,l i.2⟩

theorem aData_bdd (l : L.SmallLifts w n) (i : AIndex R) :
    ABdd w n (aData L i) := ⟨⟨l i.1.1,l i.1.2⟩,l i.2.1,l i.2.2⟩

theorem dParams_bdd (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    Bdd w (n+7) (dParams x y z) := by
  constructor
  · exact opSet_mono _ (show n+5 ≤ n+7 by omega) (tauSlope_mem hx hy hz)
  change RatFunc.C (tauSlope x y z * shift y z + tauIntercept x y z) ∈ _
  rw [map_add,map_mul]
  exact opSet_add (opSet_mul (tauSlope_mem hx hy hz)
    (opSet_mono _ (by omega) (shift_mem hy hz)))
    (opSet_mono _ (Nat.le_succ _) (tauIntercept_mem hx hy hz))

theorem aParams_bdd (hy : Bdd w n y) (hz : Bdd w n z) :
    ABdd w (n+2) (aParams y z) :=
  ⟨hy.mono (Nat.le_add_right _ _),opSet_mono _ (Nat.le_succ _) (ell_mem hy hz),
      shift_mem hy hz⟩

theorem dPoint_bdd (h : Good x y z) (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z)
    {p : Pt k} (hp : Bdd w n p) :
    Bdd w (n+9) (dPoint h p) := by
  have r : RatFunc.C (p.1 / (dParams x y z).1) ∈ opSet w (n+6) := by
    rw [map_div₀]
    exact opSet_div (opSet_mono _ (Nat.le_add_right _ 5) hp.1) (tauSlope_mem hx hy hz)
  constructor
  · exact opSet_mono _ (show n+6 ≤ n+9 by omega) r
  change RatFunc.C (p.2 - (p.1 / (dParams x y z).1) * (dParams x y z).2) ∈ _
  rw [map_sub,map_mul]
  exact opSet_sub (opSet_mono _ (by omega) hp.2)
    (opSet_mul (opSet_mono _ (Nat.le_succ _) r) (dParams_bdd hx hy hz).2)

theorem aPoint_bdd (h : Good x y z) (hy : Bdd w n y) (hz : Bdd w n z)
    {p : AData k} (hp : ABdd w n p) (hr : Bdd w n r) :
    Bdd w (n+7) (aPoint h p r) := by
  have dy := opSet_sub hp.1.1 hy.1
  have de := opSet_sub hp.1.2 hy.2
  have el := ell_mem hy hz
  have sh := shift_mem hy hz
  have alpha := opSet_div dy el
  have beta := opSet_div
    (opSet_add (opSet_mono _ (by omega) de) (opSet_mul sh (opSet_mono _ (Nat.le_succ _) dy)))
    (opSet_mono _ (by omega) el)
  have gamma := opSet_div (opSet_mono _ (Nat.le_succ _) hp.2.1) el
  have delta := opSet_mul (opSet_mono _ (Nat.le_succ _) gamma)
    (opSet_sub sh (opSet_mono _ (by omega) hp.2.2))
  have a := opSet_add (opSet_mono _ (Nat.le_succ _) alpha)
    (opSet_mul gamma (opSet_mono _ (by omega) hr.1))
  have b := opSet_add (opSet_add beta (opSet_mul delta (opSet_mono _ (by omega) hr.1)))
    (opSet_mono _ (show (n+3) ≤ (n+6) by omega)
      (opSet_mul gamma (opSet_mono _ (by omega) hr.2)))
  unfold Bdd
  simp only [aPoint,map_add,map_mul,map_div₀,map_sub]
  exact ⟨opSet_mono _ (by omega) a,b⟩

variable [Nontrivial R]

theorem small_dNet (l : L.SmallLifts w n) (i : DIndex R) :
    small w n (dNet L i).toEquiv := by
  refine ⟨liftUnit L i.1,entry L i.2,1,0,l _,l _,opSet_one _ _,opSet_zero _ _,?_⟩
  intro r
  rw [Units.val_one,one_mul,zero_add]
  rfl

theorem small_aNet (l : L.SmallLifts w n) (i : AIndex R) :
    small w (n+2) (aNet L i) := by
  have b := aData_bdd l i
  apply small_motion
  · rw [Units.val_one,map_one]; exact opSet_one _ _
  · rw [map_neg]
    exact opSet_mono _ (Nat.le_succ _) (opSet_neg b.2.2)
  · exact opSet_mono _ (Nat.le_add_right _ _) b.2.1
  exact b.1.sec_mem

theorem ref_dNet_mem (l : L.SmallLifts w n) (i : DIndex R) :
    refSet (dNet L i) ⊆ opSet w (n+3) :=
  ref_subset (by rw [dNet_X]; exact (dData_bdd l i).sec_mem)

theorem ref_dNet_mass (l : L.SmallLifts w n) (i : DIndex R) {I : Type*} [Fintype I]
    {S : Finset (RatFunc k)} {wt : I → ℝ} {χ : I → RatFunc k → Fin 4}
    (law : ArrayLaw S wt χ) (inc : opSet w (n+3) ⊆ S) :
    mass wt (fun j => seen (refSet (dNet L i)) (χ j)) = 1 :=
  ref_mass (small_dNet l i) law ((ref_dNet_mem l i).trans inc)

#print axioms dPoint_bdd
#print axioms aPoint_bdd
#print axioms small_dNet
#print axioms small_aNet
#print axioms ref_dNet_mass
end ConcreteF.SecondChart
