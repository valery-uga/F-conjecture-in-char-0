import FluctuationShift

/-!
# From offset estimates to the hypotheses of the projection inequality

The scalar laws and offsets may vary with the base point. The outer
observation and the approximating function must use the same random
configuration, since the projection acts on both terms.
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

include hq hμ in
theorem n2_add {x y : Obs B S} {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hx : n2 q μ x ≤ δ^2) (hy : n2 q μ y ≤ ε^2) :
    n2 q μ (x+y) ≤ (δ+ε)^2 := by
  rw [← embed_norm q μ hq hμ] at hx hy ⊢
  rw [map_add]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add (by nlinarith only [hx,hd] : ‖embed q μ x‖ ≤ δ)
      (by nlinarith only [hy,he]))) _

include hq hμ in
theorem n2_le {x y : Obs B S} (h : ∀ b s, |x b s| ≤ |y b s|) :
    n2 q μ x ≤ n2 q μ y :=
  integral_mono q μ hq hμ (fun b s => sq_le_sq.mpr (h b s))

include hq hμ in
theorem n2_avg (i : I) (f : Obs B S) : n2 q μ (avg q i f) ≤ n2 q μ f := by
  rw [← embed_norm q μ hq hμ, ← embed_norm q μ hq hμ,← coord_embed q μ hq]
  exact le_of_eq_of_le rfl ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
    (RationalSections.FourShifts.split (system q hq) i (embed q μ f)).symm)

include hq hμ in
theorem n2_avg3 (i j k : I) (f : Obs B S) : n2 q μ (avg3 q i j k f) ≤ n2 q μ f :=
  (n2_avg q μ hq hμ i _).trans
    ((n2_avg q μ hq hμ j _).trans (n2_avg q μ hq hμ k _))

omit [Fintype B] [Fintype I] in
theorem avg_sub (i : I) (f g : Obs B S) :
    avg q i (f-g) = avg q i f - avg q i g := by
  funext b s
  simp only [avg,wgt,Pi.sub_apply,mul_sub,sum_sub_distrib]

omit [Fintype B] [Fintype I] in
theorem avg3_sub (i j k : I) (f g : Obs B S) :
    avg3 q i j k (f-g) = avg3 q i j k f - avg3 q i j k g := by
  simp only [avg3,avg_sub]

include hq hμ in
theorem n2_split {x y f : Obs B S} {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hx : n2 q μ (x-f) ≤ δ^2) (hy : n2 q μ (f-y) ≤ ε^2) :
    n2 q μ (x-y) ≤ (δ+ε)^2 := by
  simpa only [sub_add_sub_cancel] using n2_add q μ hq hμ hd he hx hy

variable [Fintype J]
omit [Fintype B] [Fintype I] in
theorem mixed_swap (i : I) (t : J → ℝ) (F : J → Obs B S) :
    avg q i (fun b s => wgt t (fun d => F d b s)) =
      fun b s => wgt t (fun d => avg q i (F d) b s) := by
  funext b s
  exact TriEnergy.swap (q b i) t (fun x d => F d b (update s i x))

omit [Fintype B] [Fintype I] in
theorem mixed_swap3 (j k l : I) (t : J → ℝ) (F : J → Obs B S) :
    avg3 q j k l (fun b s => wgt t (fun d => F d b s)) =
      fun b s => wgt t (fun d => avg3 q j k l (F d) b s) := by
  rw [avg3,mixed_swap q l t F,mixed_swap q k t (fun d => avg q l (F d)),
    mixed_swap q j t (fun d => avg q k (avg q l (F d)))]
  rfl

variable (r : B → I → K) (a : (b : B) → (i : I) → S i → K)
  (t : J → ℝ) (e : B → J → Triple K) (F : B → Triple K → ℝ)

def read (i : I) : Obs B S := fun b s => F b (trip r a i b s)
def sampled (i : I) : Obs B S := fun b s => wgt t (fun d => F b (trip r a i b s + e b d))

omit [Fintype B] [∀ i, Fintype (S i)] in
theorem read_ignores (i : I) (hr : ∀ b, r b i ≠ 0) :
    Ignores i (read r a F i) := by
  intro b s x
  rw [read,trip_self r a i hr]
  rfl

include hq in
omit [Fintype B] in
theorem read_shift (ht : IsLaw t)
    (hF : ∀ b z, F b z ∈ Set.Icc 0 1)
    {i j k l : I} (h : Apart i j k l) {δ : ℝ}
    (hs : ∀ b d, ShiftTest q r a b i j k l (e b d) δ)
    (b : B) (s : Sample S) :
    |avg3 q j k l (sampled r a t e F i) b s -
      avg3 q j k l (read r a F i) b s| ≤ 3*δ := by
  unfold sampled
  rw [mixed_swap3 q j k l t (fun d b s => F b (trip r a i b s + e b d))]
  rw [← ht.const (avg3 q j k l (read r a F i) b s)]
  apply wgt_close ht
  intro d
  exact shift_test q r a b h (hq b) (hs b d) _ (hF b) s

include hq hμ hsub in
theorem offset_test (ht : IsLaw t) (hF : ∀ b z, F b z ∈ Set.Icc 0 1)
    {i j k l : I} (h : Apart i j k l) {δ ε : ℝ}
    (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hs : ∀ b d, ShiftTest q r a b i j k l (e b d) δ)
    (p : B → ℝ) (hb : n2 q μ (diff (sampled r a t e F i) p) ≤ ε^2) :
    n2 q μ (avg3 q j k l (diff (read r a F i) p)) ≤ (3*δ+ε)^2 := by
  let X := read r a F i
  let Y := sampled r a t e F i
  let Z : Obs B S := constObs p
  have hx : n2 q μ (avg3 q j k l X - avg3 q j k l Y) ≤ (3*δ)^2 := by
    apply n2_bound q μ hq hμ hsub
    intro b s
    rw [Pi.sub_apply,Pi.sub_apply,abs_sub_comm]
    exact read_shift q hq r a t e F ht hF h hs b s
  change n2 q μ (avg3 q j k l (X-Z)) ≤ _
  rw [avg3_sub]
  refine n2_split q μ hq hμ (by positivity) he hx ?_
  rw [← avg3_sub]
  exact (n2_avg3 q μ hq hμ j k l _).trans hb

#print axioms offset_test
end ConcreteF.Fluct
