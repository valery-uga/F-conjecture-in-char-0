import FRMomEnergyRow
import FRMomEnergy
import FolnerTableLoss

/-!
# The energy estimates on a finite table

For functions supported on the original core, the exact action permits
a common expansion by every motion of arithmetic depth at most d.
Neither the membership nor the color tests below require invariance of
the original weights.
-/

open scoped Classical BigOperators
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

variable {k A : Type*} [Field k] [Fintype A] (T : Table k)
    {w : k} {d : ℕ} {g : Posn k}

def Named (W : T.Active → Prop) (x y z : RatFunc k) : Prop :=
  ∀ i, W i → tricolor (T.colors i x) (T.colors i y) (T.colors i z)

def tableRead (w : k) (d : ℕ) (X : A → RatFunc k)
    (i : T.Rows (T.expand w d)) (a : A) :=
  T.χ (T.expand w d) i (X a)

theorem shift_indicator_nonneg (g : Posn k) (W : T.Active → Prop) (i : T.Point) :
    0 ≤ shift T g (indicator T W) i := flag_nn _

theorem shift_triangle {W : T.Active → Prop} {x y z : RatFunc k}
    (named : Named T W x y z) (g : Posn k) (i : T.Point) :
    shift T g (indicator T W) i ≤
      flag (tricolor (T.read i (g x)) (T.read i (g y)) (T.read i (g z))) := by
  rw [← T.read_pull, ← T.read_pull, ← T.read_pull]
  apply flag_mono
  rintro ⟨h,hy⟩
  exact named (⟨_,h⟩,_) hy

theorem shifted_weight (hg : small w d g) (W : T.Active → Prop) :
    wgt (T.W (T.expand w d)) (fun i => shift T g (indicator T W)
      (row T (T.expand w d) i)) = mass T.wt W := by
  have e := sqNorm_rows T (T.expand w d) _
    (shift_support T hg _ (indicator_support T W))
  rw [sqNorm_shift,sqNorm_indicator] at e
  refine Eq.trans (wgt_congr _ ?_) e.symm
  intro i
  change shift T g (indicator T W) _ = (shift T g (indicator T W)
    (row T (T.expand w d) i)) ^ 2
  unfold shift indicator flag
  split <;> norm_num

def member (w : k) (d : ℕ) (x : RatFunc k) :=
  x ∈ opSet w d ∧ isSection x

omit [Fintype A] in
theorem member_plane {X : A → RatFunc k} (hx : ∀ a, member w d (X a)) :
    inPlane X := ⟨0,1,one_ne_zero,fun i => ⟨_, (hx i).2, by simp⟩⟩

theorem triangle_cap (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    {x y z : RatFunc k} (hx : member w d x) (hy : member w d y) (hz : member w d z) :
    mass (T.W (T.expand w d)) (fun i => tricolor (T.χ (T.expand w d) i x)
      (T.χ (T.expand w d) i y) (T.χ (T.expand w d) i z)) ≤ 2 := by
  have mem (i : Fin 3) : member w d (![x,y,z] i) := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  let P := fun χ : RatFunc k → Fin 4 => tricolor (χ x) (χ y) (χ z)
  have e (χ : RatFunc k → Fin 4) : P χ ↔ allActive (χ ∘ ![x,y,z]) := by
    have f : χ ∘ ![x,y,z] = ![χ x,χ y,χ z] := by
      funext j; fin_cases j <;> rfl
    rw [f]; exact tricolor_iff _ _ _
  apply le_trans (T.expanded_le _ P zero_le_one size ?_) (by norm_num)
  intro g hg
  simp_rw [e]
  exact (h g hg).triple T.nn _ (fun i => (mem i).1) (member_plane mem)
    (by rw [Fintype.card_fin])

omit [Fintype A] in
theorem three_cap (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    {X Y Z : A → RatFunc k}
    (hx : ∀ a, member w d (X a)) (hy : ∀ a, member w d (Y a))
    (hz : ∀ a, member w d (Z a))
    {N : ℕ} (a b c : Fin N → A) :
    mass (T.W (T.expand w d)) (fun i => allActive (sampleColors
      (tableRead T w d X i) (tableRead T w d Y i) (tableRead T w d Z i) a b c)) ≤
      9*(N:ℝ)^2 := by
  let f : Samples N N → RatFunc k := Sum.elim (X ∘ a) (Sum.elim (Y ∘ b) (Z ∘ c))
  have hf (j : Samples N N) : member w d (f j) := by
    rcases j with j|j|j
    · exact hx _
    · exact hy _
    · exact hz _
  let P := fun χ : RatFunc k → Fin 4 => allActive (χ ∘ f)
  have eq (i : T.Rows (T.expand w d)) :
      sampleColors (tableRead T w d X i) (tableRead T w d Y i) (tableRead T w d Z i) a b c =
      T.χ (T.expand w d) i ∘ f := by
    funext j; rcases j with j|j|j <;> rfl
  have bound := T.expanded_le _ P
    (show 0 ≤ (Fintype.card (Samples N N) : ℝ)^2/2 by positivity) size
    (fun g hg => (h g hg).plane T.nn f (fun j => (hf j).1) (member_plane hf))
  simp_rw [eq]
  apply bound.trans_eq
  simp only [Samples,Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
  ring

omit [Fintype A] in
theorem two_cap (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    {X Y : A → RatFunc k} {z o u : RatFunc k}
    (hx : ∀ a, member w d (X a)) (hy : ∀ a, member w d (Y a))
    (hz : member w d z) (lx : ∀ a, runs o u (X a)) (ly : ∀ a, runs o u (Y a))
    {N : ℕ} (a b : Fin N → A) :
    mass (T.W (T.expand w d)) (fun i => allActive (fun j : Option (Fin N ⊕ Fin N) =>
      j.elim (T.χ (T.expand w d) i z) (Sum.elim (tableRead T w d X i ∘ a)
        (tableRead T w d Y i ∘ b)))) ≤ 4*(N:ℝ) := by
  let f : Fin N ⊕ Fin N → RatFunc k := Sum.elim (X ∘ a) (Y ∘ b)
  have hf (j : Fin N ⊕ Fin N) : member w d (f j) ∧ runs o u (f j) := by
    rcases j with j|j
    · exact ⟨hx _,lx _⟩
    · exact ⟨hy _,ly _⟩
  have eq (i : T.Rows (T.expand w d)) :
      (fun j : Option (Fin N ⊕ Fin N) => j.elim (T.χ (T.expand w d) i z)
        (Sum.elim (tableRead T w d X i ∘ a) (tableRead T w d Y i ∘ b))) =
      (fun j : Option (Fin N ⊕ Fin N) => T.χ (T.expand w d) i (j.elim z f)) := by
    funext j; rcases j with _|j|j <;> rfl
  simp_rw [eq]
  refine (T.expanded_line h size f (fun j => (hf j).1.1) hz.1
    (fun j => (hf j).2) (fun j => (hf j).1.2) hz.2).trans_eq ?_
  simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add]; ring

theorem mix_weight (q : A → ℝ) (f : A → T.Point → ℝ)
    (U : Finset (Posn k)) (hf : ∀ a i, i.1 ∉ U → f a i = 0) :
    wgt (T.W U) (fun i => (wgt q fun a => f a (row T U i))^2) =
      sqNorm T (mix T q f) :=
  (sqNorm_rows T U _ (mix_support T q f U hf)).symm

theorem axis_weight (q : A → ℝ) (U : Finset (Posn k)) (f : A → A → A → T.Point → ℝ)
    (hf : ∀ a b c i, i.1 ∉ U → f a b c i = 0) :
    wgt (T.W U) (fun i => axis q q q (fun a b c => f a b c (row T U i))) =
      wgt q (fun b => wgt q (fun c => sqNorm T (mix T q (fun a => f a b c)))) := by
  unfold axis
  rw [swap (T.W U) q]
  apply wgt_congr
  intro b
  rw [swap (T.W U) q]
  exact wgt_congr q (fun c => mix_weight T _ _ _ (fun a => hf a b c))

theorem axis2_weight (q : A → ℝ) (U : Finset (Posn k)) (f : A → A → T.Point → ℝ)
    (hf : ∀ a b i, i.1 ∉ U → f a b i = 0) :
    wgt (T.W U) (fun i => axis2 q (fun a b => f a b (row T U i))) =
      wgt q (fun a => sqNorm T (mix T q (f a))) := by
  unfold axis2
  rw [swap (T.W U) q]
  exact wgt_congr q (fun a => mix_weight T _ _ _ (hf a))

#print axioms shifted_weight
#print axioms triangle_cap
#print axioms three_cap
#print axioms two_cap
#print axioms axis_weight
#print axioms axis2_weight

end ConcreteF.TriEnergy
