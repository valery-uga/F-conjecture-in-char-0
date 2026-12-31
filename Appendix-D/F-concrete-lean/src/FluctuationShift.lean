import FluctuationQuartet
import FluctuationWeighted

/-!
# Inserting a specified triple of offsets into a product sample

For a fixed row choose three other directions using the Vandermonde
calculation. Shifting those scalar laws by the three coefficients changes
a conditional row expectation by at most the sum of the three errors.
-/
open scoped BigOperators Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.FourShifts
open Finset Function
noncomputable section
namespace ConcreteF.Fluct

universe u v w
variable {A D E : Type*} [Fintype A] [Fintype D] [Fintype E]
  {B : Type u} {I : Type v} {S : I → Type w} {K : Type*} [Field K]

theorem wgt_close {q : A → ℝ} (hq : IsLaw q) {f g : A → ℝ} {δ : ℝ}
    (h : ∀ a, |f a - g a| ≤ δ) : |wgt q f - wgt q g| ≤ δ := by
  have eq : wgt q f - wgt q g = wgt q (fun a => f a - g a) := by
    simp only [wgt,mul_sub,sum_sub_distrib]
  rw [eq]
  exact abs_le.mpr ⟨(hq.const (-δ)).symm.trans_le
    (wgt_mono hq.nn (fun a => (abs_le.mp (h a)).1)), hq.le (fun a => (abs_le.mp (h a)).2)⟩

theorem wgt_unit {q : A → ℝ} (hq : IsLaw q) {f : A → ℝ}
    (h : ∀ a, f a ∈ Set.Icc 0 1) : wgt q f ∈ Set.Icc 0 1 :=
  ⟨wgt_nn hq.nn (fun a => (h a).1), hq.le (fun a => (h a).2)⟩

def Near (q : A → ℝ) (a : A → K) (u : K) (δ : ℝ) : Prop :=
  ∀ f : K → ℝ, (∀ z, f z ∈ Set.Icc 0 1) →
    |wgt q (fun t => f (a t + u)) - wgt q (fun t => f (a t))| ≤ δ

theorem product_near {q : A → ℝ} {r : D → ℝ} {s : E → ℝ}
    (hq : IsLaw q) (hr : IsLaw r) (hs : IsLaw s)
    {a : A → K} {b : D → K} {c : E → K} {u v w : K} {δ : ℝ}
    (ha : Near q a u δ) (hb : Near r b v δ) (hc : Near s c w δ)
    (F : K → K → K → ℝ) (hF : ∀ x y z, F x y z ∈ Set.Icc 0 1) :
    |av q r s (fun i j l => F (a i + u) (b j + v) (c l + w)) -
      av q r s (fun i j l => F (a i) (b j) (c l))| ≤ 3*δ := by
  let G x y := wgt s (fun l => F x y (c l))
  let H x := wgt r (fun j => G x (b j))
  have g (x y : K) : G x y ∈ Set.Icc 0 1 := wgt_unit hs fun _ => hF _ _ _
  have h (x : K) : H x ∈ Set.Icc 0 1 := wgt_unit hr fun _ => g _ _
  have e₁ := ha H h
  have e₂ := wgt_close hq (f := fun i => wgt r (fun j => G (a i+u) (b j+v)))
    (g := fun i => H (a i+u)) fun i => hb (G (a i+u)) (g _)
  have e₃ := wgt_close hq
    (f := fun i => wgt r (fun j => wgt s (fun l => F (a i+u) (b j+v) (c l+w))))
    (g := fun i => wgt r (fun j => G (a i+u) (b j+v)))
    (fun i => wgt_close hr (fun j => hc (F (a i+u) (b j+v)) (hF _ _)))
  refine (abs_sub_le _ (wgt q (fun i => H (a i+u))) _).trans ?_
  refine le_trans (add_le_add (le_trans (abs_sub_le _ (wgt q
    (fun i => wgt r (fun j => G (a i+u) (b j+v)))) _) (add_le_add e₃ e₂)) e₁) ?_
  linarith

variable [Fintype I]

def put (s : I → K) (j k l : I) (x y z : K) :=
  update (update (update s j x) k y) l z

omit [Fintype I] [Field K] in
theorem draw_put (d : (i : I) → S i → K) (s : Sample S)
    (j k l : I) (x : S j) (y : S k) (z : S l) :
    (fun n => d n ((update (update (update s j x) k y) l z) n)) =
    put (fun n => d n (s n)) j k l (d j x) (d k y) (d l z) := by
  ext n
  by_cases nl : n = l
  · subst n
    simp [put]
  by_cases nk : n = k
  · subst n
    simp [put,nl]
  by_cases nj : n = j
  · subst n
    simp [put,nl,nk]
  simp [put,nl,nk,nj]

theorem offset_step (r s : I → K) (i : I) (x a : K) :
    offset r (update s i (x+a)) = offset r (update s i x) + a • axis (r i) := by
  rw [offset_split,offset_split,add_smul]
  abel

theorem offset_put (r s : I → K) {i j k l : I} (h : Apart i j k l)
    (x y z u v w : K) :
    offset r (put s j k l (x+u) (y+v) (z+w)) =
    offset r (put s j k l x y z) + (u • axis (r j) + v • axis (r k) + w • axis (r l)) := by
  unfold put
  rw [offset_step,update_comm h.kl,offset_step,update_comm h.jl,update_comm h.jk,
    offset_step,update_comm h.jk.symm,update_comm h.jl.symm,update_comm h.kl.symm]
  abel

variable [∀ i, Fintype (S i)] (q : ScalarLaws B S)
  (r : B → I → K) (a : (b : B) → (i : I) → S i → K)

def trip (i : I) (b : B) (s : Sample S) : Triple K :=
  labels (r b i) (offset (r b) (fun t => a b t (s t)))

omit [∀ i, Fintype (S i)] in
theorem trip_self (i : I) (hr : ∀ b, r b i ≠ 0) (b : B) (s : Sample S) (v : S i) :
    trip r a i b (update s i v) = trip r a i b s := by
  have e : (fun t => a b t (update s i v t)) =
      update (fun t => a b t (s t)) i (a b i v) := by
    ext t
    by_cases ht : t = i
    · subst t; simp
    simp [ht]
  rw [trip,e,own_ignored _ (hr b)]
  rfl

/-- A shift can be realized by independent translations on three
sampled coordinates. All data in this predicate are finite. -/
def ShiftTest (b : B) (i j k l : I) (e : Triple K) (δ : ℝ) :=
  ∃ u v w : K, labels (r b i) (u • axis (r b j) + v • axis (r b k) + w • axis (r b l)) = e ∧
    Near (q b j) (a b j) u δ ∧ Near (q b k) (a b k) v δ ∧ Near (q b l) (a b l) w δ

theorem shift_test (b : B) {i j k l : I} (h : Apart i j k l) {e : Triple K} {δ : ℝ}
    (hq : ∀ n, IsLaw (q b n)) (test : ShiftTest q r a b i j k l e δ)
    (F : Triple K → ℝ) (hF : ∀ x, F x ∈ Set.Icc 0 1) (s : Sample S) :
    |avg3 q j k l (fun b t => F (trip r a i b t + e)) b s -
      avg3 q j k l (fun b t => F (trip r a i b t)) b s| ≤ 3*δ := by
  obtain ⟨u,v,w,he,hu,hv,hw⟩ := test
  let d (n : I) := a b n (s n)
  let G x y z := F (labels (r b i) (offset (r b) (put d j k l x y z)))
  have hh := product_near (hq j) (hq k) (hq l) hu hv hw G (fun _ _ _ => hF _)
  have e'' (x y z : K) :
      G (x+u) (y+v) (z+w) = F (labels (r b i) (offset (r b) (put d j k l x y z)) + e) := by
    unfold G
    rw [offset_put _ _ h,labels_add,he]
  simp only [e''] at hh
  simp only [avg3,avg,trip,draw_put]
  exact hh

#print axioms product_near
#print axioms shift_test
end ConcreteF.Fluct
