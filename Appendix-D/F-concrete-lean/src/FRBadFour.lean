import FRBadStar
import FRAvg

/-!
# Four random parameters for the star

When the data are bad and a mixed second direction has been chosen, the
four parameters meet the six initial color requirements with probability
at least h^6/512. We use the affine mixing bound twice at threshold h/2.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final.Star
open Ring (inverse)
variable {R : Type*} [CommRing R] [Fintype R]
  {I J : Type*} [Fintype I] [Fintype J]
  {h : ℝ} {χ : Coloring R} {x u v : Pt R}

/-- A lower bound valid in each selected fiber needs no assumption
on the unselected fibers. -/
theorem fiber_lower (A : I → Prop) (B : I × J → Prop) (c : ℝ)
    (hit : ∀ i, A i → c ≤ prob (fun j => B (i,j))) :
    prob A * c ≤ prob B := by
  rw [prob_prod, prob, Finset.expect_mul]
  apply expect_mono
  intro i
  by_cases hi : A i
  · rw [flag_true hi, one_mul]
    exact hit i hi
  rw [flag_false hi, zero_mul]
  exact prob_nn _

theorem erase (P Q : I → Prop) :
    prob P - prob Q ≤ prob (fun i => P i ∧ ¬Q i) := by
  rw [sub_le_iff_le_add]
  apply le_trans _ (prob_union_le _ _)
  exact prob_mono fun i hi => (em (Q i)).elim Or.inr (fun hn => .inl ⟨hi,hn⟩)

theorem unit_loss (P : R → Prop) :
    prob P - nonunitRate R ≤ prob (fun s => IsUnit s ∧ P s) := by
  apply le_trans (erase P (fun s => ¬IsUnit s))
  exact prob_mono fun _ h => ⟨not_not.mp h.2,h.1⟩

theorem small_nonunit (hh : 0 < h) (h1 : h ≤ 1)
    (hwQ : 2^16 * nonunitRate R ≤ h^10) : nonunitRate R ≤ h/2 := by
  have t : h^10 ≤ h := by
    simpa only [pow_one] using (pow_le_pow_of_le_one hh.le h1 (show 1 ≤ 10 by decide))
  linarith

theorem ray_lower {c : Fin 4} (hw : nonunitRate R ≤ h/2) (hc : h ≤ share χ x u c) :
    h/2 ≤ prob (ray χ x u c) := by
  have inv2 {b : R} (hb : IsUnit b) : inverse (inverse b) = b := by
    apply hb.ringInverse.mul_right_cancel
    rw [Ring.inverse_mul_cancel _ hb.ringInverse, Ring.mul_inverse_cancel _ hb]
  have e := unit_loss (fun s : R => χ (linePt x u s) = c)
  change share χ x u c - _ ≤ _ at e
  refine (show h/2 ≤ _ from le_trans (by linarith) e).trans ?_
  apply prob_le_of_injOn rfl _ inverse
  · intro a ha b hb eq
    exact (inv2 ha.1).symm.trans ((congrArg inverse eq).trans (inv2 hb.1))
  · intro a ha
    exact ⟨ha.1.ringInverse, by rw [inv2 ha.1]; exact ha.2⟩

def rich (χ : Coloring R) (x u v : Pt R) (h : ℝ) (i : R) :=
  h ≤ share χ x (v+i•u) 0 ∧ h ≤ share χ x (v+i•u) 3

def pair (χ : Coloring R) (x u v : Pt R) (i : R) (z : R × R) :=
  IsUnit z.2 ∧ ray χ x (v+(i-z.2)•u) 3 z.1

theorem pair_lower (hh : 0 < h) (hw : nonunitRate R ≤ h/2)
    (hc : bad χ x u v h) (i : R) : h^2/4 ≤ prob (pair χ x u v i) := by
  let P (t : R) := rich χ x u v h (i-t)
  let A (t : R) := IsUnit t ∧ P t
  have probP : h ≤ prob P := by
    have e : prob P = prob (rich χ x u v h) :=
      expect_eq_of_injective (fun t => i-t) (by intro a b e; exact sub_right_injective e)
        (fun j => flag (rich χ x u v h j))
    exact e.symm ▸ hc.2.2.2
  have probA : h/2 ≤ prob A := by
    apply le_trans _ (unit_loss P)
    linarith
  let B := fun z : R × R => pair χ x u v i z.swap
  calc
    h^2/4 = h/2 * (h/2) := by ring
    _ ≤ prob A * (h/2) := mul_le_mul_of_nonneg_right probA (by positivity)
    _ ≤ prob B := by
      apply fiber_lower
      intro a ha
      have eq : prob (ray χ x (v+(i-a)•u) 3) ≤ prob (fun b : R => B (a,b)) :=
        prob_mono (fun _ hb => ⟨ha.1, hb⟩)
      exact (ray_lower hw ha.2.2).trans eq
    _ = prob (pair χ x u v i) :=
      Fintype.expect_equiv (Equiv.prodComm R R) _ _ (fun _ => rfl)

def shortage (S T : R → Prop) (h : ℝ) (b : R × R) :=
  prob (fun z => S z ∧ T (b.1 + b.2*z)) < h^2/2

/-- The affine mixing estimate used below, with errors on the entire ring. -/
def Mixing (R : Type*) [CommRing R] [Fintype R] : Prop :=
  ∀ (S T : R → Prop) {d : ℝ}, 0 < d → d ≤ prob S → d ≤ prob T →
    prob (shortage S T d) ≤ 4 * nonunitRate R / d^4

theorem four_lower (mix : Mixing R) (hh : 0 < h) (h1 : h ≤ 1)
    (hwQ : 2^16 * nonunitRate R ≤ h^10)
    (hc : bad χ x u v h) {i : R} (hi : rich χ x u v h i) :
    h^6/512 ≤ prob (four χ x u v i) := by
  let C := ray χ x u 2
  let A := ray χ x u 0
  let T := ray χ x (v+i•u) 3
  have hw := small_nonunit hh h1 hwQ
  have hc' : h/2 ≤ prob C := ray_lower hw hc.2.2.1
  have ha' : h/2 ≤ prob A := ray_lower hw hc.2.1
  have ht' : h/2 ≤ prob T := ray_lower hw hi.2
  let B (z : R × R) := shortage C T (h/2) z ∨ shortage A T (h/2) z
  have hB : prob B ≤ h^2/8 := by
    apply le_trans (prob_union_le _ _)
    apply le_trans (add_le_add (mix C T (by positivity) hc' ht')
        (mix A T (by positivity) ha' ht'))
    have h6 : h^10 ≤ h^6 := pow_le_pow_of_le_one hh.le h1 (by decide)
    field_simp
    linarith only [hh,hwQ,h6,pow_pos hh 6]
  let P (z : R × R) := pair χ x u v i z ∧ ¬ B z
  have hP : h^2/8 ≤ prob P := by
    apply le_trans _ (erase (pair χ x u v i) B)
    linarith only [hB, pair_lower hh hw hc i]
  calc
    _ = h^2/8 * ((h/2)^2/2 * ((h/2)^2/2)) := by ring
    _ ≤ prob P * ((h/2)^2/2 * ((h/2)^2/2)) :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    _ ≤ prob (four χ x u v i) := by
      apply fiber_lower
      intro z hz
      let F (a : R) := C a ∧ T (z.1 + z.2*a)
      let G (a : R) := A a ∧ T (z.1 + z.2*a)
      have hF : (h/2)^2/2 ≤ prob F := le_of_not_gt (fun f => hz.2 (.inl f))
      have hG : (h/2)^2/2 ≤ prob G := le_of_not_gt (fun g => hz.2 (.inr g))
      refine le_trans (mul_le_mul hF hG (by positivity) (prob_nn F)) ?_
      rw [← prob_product]
      exact prob_mono fun a ha => ⟨hz.1.1, hz.1.2, ha⟩

#print axioms four_lower
end ConcreteF.Final.Star
