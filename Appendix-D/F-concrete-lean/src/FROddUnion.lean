import FROddCover

/-!
# Adding costs of the six events and of the ordered namings

No disjointness is needed for this step. All averages in the proof
are real finite sums, and there is no hypothesis about invariance
under permuting the labels or the colors.
-/
open scoped Classical BigOperators
open RationalSections RationalSections.Rooted RationalSections.Blocks.IntegralHesse
open RationalSections.Compactness RationalSections.Localization
noncomputable section
namespace ConcreteF.Final.Odd

variable {R : Type*} [CommRing R] [Fintype R]
variable {A I : Type*} [Fintype A] [Fintype I]

theorem union_bound {w : I → ℝ} (hw : ∀ r, 0 ≤ w r)
    {P Q : I → A → Prop} {p q : ℝ}
    (hP : wgt w (fun r => prob (P r)) ≤ p)
    (hQ : wgt w (fun r => prob (Q r)) ≤ q) :
    wgt w (fun r => prob fun a => P r a ∨ Q r a) ≤ p + q :=
  le_trans (wgt_mono hw (fun r => prob_union_le (P r) (Q r)))
    ((wgt_add w (fun r => prob (P r)) (fun r => prob (Q r))).trans_le
      (add_le_add hP hQ))

theorem union_six {w : I → ℝ} (hw : ∀ r, 0 ≤ w r)
    (P Q T U V W : I → A → Prop) {p q t u v z : ℝ}
    (hP : wgt w (fun r => prob (P r)) ≤ p)
    (hQ : wgt w (fun r => prob (Q r)) ≤ q)
    (hT : wgt w (fun r => prob (T r)) ≤ t)
    (hU : wgt w (fun r => prob (U r)) ≤ u)
    (hV : wgt w (fun r => prob (V r)) ≤ v)
    (hW : wgt w (fun r => prob (W r)) ≤ z) :
    wgt w (fun r => prob fun a => P r a ∨ Q r a ∨ T r a ∨ U r a ∨ V r a ∨ W r a) ≤
      p + (q + (t + (u + (v + z)))) :=
  union_bound hw hP (union_bound hw hQ (union_bound hw hT
    (union_bound hw hU (union_bound hw hV hW))))

theorem finite_union {J : Type*} [Fintype J] (w : I → ℝ) (hw : ∀ r, 0 ≤ w r)
    (E : I → Prop) (P : J → I → Prop)
    (cov : ∀ i, E i → ∃ j, P j i) :
    mass w E ≤ ∑ j, mass w (P j) := by
  unfold mass
  rw [Finset.sum_comm (f := fun j i => w i * flag (P j i))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  by_cases he : E i
  · obtain ⟨j,hj⟩ := cov i he
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => flag (P j i))
      (fun _ _ => flag_nn _) (Finset.mem_univ j))
    rw [flag_true he, flag_true hj]
  rw [flag_false he]
  exact Finset.sum_nonneg fun _ _ => flag_nn _

theorem all_namings (X : A → Hesse → Pt R) (w : I → ℝ)
    (hw : ∀ r, 0 ≤ w r) (χ : I → Coloring R)
    {d η θ C : ℝ} (hd : η ≤ d) (nn : 0 ≤ C)
    (bound : ∀ (p : Paint) (i j k : Hesse), general i j k →
      wgt w (fun r => prob fun a => six (X a) (recol p (χ r)) i j k d η θ) ≤ C) :
    (𝔼 a, mass w (fun r => oddGood (χ r) (X a))) ≤ 2592 * C := by
  let P : Naming → I → A → Prop := fun n r a => namedSix (X a) (χ r) d η θ n
  calc
    _ ≤ 𝔼 a, ∑ n : Naming, mass w (fun r => P n r a) :=
      expect_mono fun a => finite_union w hw _ (fun n r => P n r a) (fun _ => cover θ hd)
    _ = ∑ n : Naming, 𝔼 a, mass w (fun r => P n r a) := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _n : Naming, C := by
      apply Finset.sum_le_sum
      rintro ⟨p,t,g⟩ _
      rw [← mass_expect]
      exact bound p t.1 t.2.1 t.2.2 g
    _ = Fintype.card Naming * C := by rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast total_namings) nn

#print axioms union_six
#print axioms all_namings
end ConcreteF.Final.Odd
