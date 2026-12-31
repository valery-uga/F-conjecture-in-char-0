import FluctuationOffset
import FluctuationMissing

/-!
# Three empirical color frequencies produce a valid row test

Independent offsets are sampled from a common finite law. Its support and
the pointwise readings can depend on the chart. The first three inputs are
single-column mean-square errors, so the estimate is independent of the
number of colors, charts, or sample values in a prescribed list.
-/

open scoped BigOperators Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.FourShifts
open Finset Function
noncomputable section
namespace ConcreteF.Fluct

universe u v w
variable {B : Type u} {I : Type v} {S : I → Type w} {K J : Type*}
  [Field K] [Fintype B] [Fintype I] [∀ i, Fintype (S i)]
variable (q : ScalarLaws B S) (μ : B → ℝ)
  (hq : ∀ b i, IsLaw (q b i)) (hμ : ∀ b, 0 ≤ μ b)
  (hsub : ∑ b, μ b ≤ 1)

theorem abs_mul_le {x y : ℝ} (hy : y ∈ Set.Icc 0 1) : |x*y| ≤ |x| := by
  rw [abs_mul,abs_of_nonneg hy.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hy.2

theorem unit_mul {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    x*y ∈ Set.Icc 0 1 :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

include hq hμ in
theorem three_frequencies {X Y Z : Obs B S} {P Q U : B → ℝ} {ε : ℝ}
    (he : 0 ≤ ε) (hy : ∀ b s, Y b s ∈ Set.Icc 0 1) (hz : ∀ b s, Z b s ∈ Set.Icc 0 1)
    (hp : ∀ b, P b ∈ Set.Icc 0 1) (hq' : ∀ b, Q b ∈ Set.Icc 0 1)
    (hx : n2 q μ (diff X P) ≤ ε^2) (hY : n2 q μ (diff Y Q) ≤ ε^2)
    (hZ : n2 q μ (diff Z U) ≤ ε^2) :
    n2 q μ (diff (fun b s => X b s * Y b s * Z b s)
      (fun b => P b * Q b * U b)) ≤ (3*ε)^2 := by
  let A : Obs B S := fun b s => X b s * Y b s * Z b s
  let D : Obs B S := fun b s => P b * Y b s * Z b s
  let E : Obs B S := fun b s => P b * Q b * Z b s
  let F : Obs B S := fun b _ => P b * Q b * U b
  have e₁ : n2 q μ (A-D) ≤ ε^2 := by
    refine le_trans (n2_le q μ hq hμ ?_) hx
    intro b s
    simp only [A,D,Pi.sub_apply,diff,← sub_mul]
    exact (abs_mul_le (hz b s)).trans (abs_mul_le (hy b s))
  have e₂ : n2 q μ (D-E) ≤ ε^2 := by
    refine le_trans (n2_le q μ hq hμ ?_) hY
    intro b s
    simp only [D,E,Pi.sub_apply,diff,← sub_mul,← mul_sub]
    rw [mul_comm (P b)]
    exact (abs_mul_le (hz b s)).trans (abs_mul_le (hp b))
  have e₃ : n2 q μ (E-F) ≤ ε^2 := by
    refine le_trans (n2_le q μ hq hμ ?_) hZ
    intro b s
    simp only [E,F,Pi.sub_apply,diff,← mul_sub]
    rw [mul_comm (P b * Q b)]
    exact abs_mul_le (unit_mul (hp b) (hq' b))
  rw [show 3*ε = ε+(ε+ε) by ring]
  exact n2_split q μ hq hμ he (add_nonneg he he) e₁ (n2_split q μ hq hμ he he e₂ e₃)

variable [Fintype J]

def prod3 (t : J → ℝ) (d : Triple J) : ℝ := t d.1 * t d.2.1 * t d.2.2

theorem prod3_av (t : J → ℝ) (g : Triple J → ℝ) :
    wgt (prod3 t) g = av t t t (fun x y z => g (x,y,z)) := by
  simp only [wgt,av,prod3,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem prod3_law {t : J → ℝ} (ht : IsLaw t) : IsLaw (prod3 t) where
  nn d := mul_nonneg (mul_nonneg (ht.nn _) (ht.nn _)) (ht.nn _)
  total := by
    have e := prod3_av t (fun _ => 1)
    simpa only [av,wgt,mul_one,ht.total] using e

abbrev Reading (I B K : Type*) := I → B → K → Fin 4
abbrev Profile (I B : Type*) := I → Fin 4 → B → ℝ

def events (X Y Z : Reading I B K) (p : Fin 4) (i : I) (b : B) (s : Triple K) : ℝ :=
  flag (X i b s.1 = (pattern p).1 ∧ Y i b s.2.1 = (pattern p).2.1 ∧
    Z i b s.2.2 = (pattern p).2.2)

def predict (P Q U : Profile I B) (p : Fin 4) (i : I) (b : B) :=
  P i (pattern p).1 b * Q i (pattern p).2.1 b * U i (pattern p).2.2 b

def independent (e : B → J → K) (b : B) (d : Triple J) : Triple K :=
  (e b d.1,e b d.2.1,e b d.2.2)

variable (r : B → I → K) (a : (b : B) → (i : I) → S i → K)
    (t : J → ℝ) (e : B → J → K)

def hit (X Y Z : Reading I B K) (p : Fin 4) (i : I) : Obs B S :=
  read r a (events X Y Z p i) i

def empirical (X : Reading I B K) (coord : Triple K → K) (i : I) (c : Fin 4) : Obs B S :=
  fun b s => mass t (fun d => X i b (coord (trip r a i b s) + e b d) = c)

def Bits (X : Reading I B K) (P : Profile I B) (coord : Triple K → K) (ε : ℝ) :=
  (∀ i c b, P i c b ∈ Set.Icc 0 1) ∧
  ∀ i c, n2 q μ (diff (empirical r a t e X coord i c) (P i c)) ≤ ε^2

omit [Fintype B] [∀ i, Fintype (S i)] in
theorem sampled_events (X Y Z : Reading I B K) (p : Fin 4) (i : I) :
    sampled r a (prod3 t) (independent e) (events X Y Z p i) i =
      fun b s =>
        empirical r a t e X Prod.fst i (pattern p).1 b s *
        empirical r a t e Y (fun z => z.2.1) i (pattern p).2.1 b s *
        empirical r a t e Z (fun z => z.2.2) i (pattern p).2.2 b s := by
  funext b s
  unfold sampled
  rw [prod3_av]
  exact av_test t t t (fun d => X i b ((trip r a i b s).1 + e b d) = (pattern p).1)
    (fun d => Y i b ((trip r a i b s).2.1 + e b d) = (pattern p).2.1)
    (fun d => Z i b ((trip r a i b s).2.2 + e b d) = (pattern p).2.2)

include hq hμ hsub in
theorem ready (hr : ∀ b i, r b i ≠ 0) (ht : IsLaw t)
    {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hs : ∀ b i j k l, Apart i j k l → ∀ d : Triple J,
       ShiftTest q r a b i j k l (independent e b d) δ)
    {X Y Z : Reading I B K} {P Q U : Profile I B}
    (hx : Bits q μ r a t e X P Prod.fst ε)
    (hy : Bits q μ r a t e Y Q (fun z => z.2.1) ε)
    (hz : Bits q μ r a t e Z U (fun z => z.2.2) ε) :
    Ready q μ (3*δ+3*ε) (hit r a X Y Z) (predict P Q U) := by
  have fe (p : Fin 4) (i : I) (b : B) (z : Triple K) :
      events X Y Z p i b z ∈ Set.Icc 0 1 := ⟨flag_nn _,flag_le _⟩
  have emp (R : Reading I B K) (c : Triple K → K) (i : I) (j : Fin 4) (b : B) (s : Sample S) :
      empirical r a t e R c i j b s ∈ Set.Icc 0 1 :=
    ⟨mass_nn ht.nn _,ht.mass_le _⟩
  refine ⟨fun p i b _ => fe p i b _,
    fun p i b => unit_mul (unit_mul (hx.1 _ _ _) (hy.1 _ _ _)) (hz.1 _ _ _),
    fun p i => read_ignores r a _ i (fun b => hr b i),?_⟩
  intro p i j k l h
  refine offset_test q μ hq hμ hsub r a (prod3 t) (independent e) (events X Y Z p i)
    (prod3_law ht) (fe p i) h hd (by positivity : 0 ≤ 3*ε) (fun b => hs b i j k l h) _ ?_
  rw [sampled_events]
  exact three_frequencies q μ hq hμ he (emp _ _ _ _) (emp _ _ _ _)
    (hx.1 _ _) (hy.1 _ _) (hx.2 _ _) (hy.2 _ _) (hz.2 _ _)

#print axioms ready
end ConcreteF.Fluct
